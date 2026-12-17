"""Arithmetic check of the 31/19 extension. The only prior bounds are from hand13."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import sys

root=Path(__file__).resolve().parent
sys.path.insert(0,str(root.parent/'hand13'))
import check as old

letters='FBPQRSTU'
marks=letters[2:]
weight=dict(zip(letters,(0,-12,53,41,15,20,-23,-18)))
def key(a,b,k):
    return ''.join(sorted((a,b),key=letters.index))+str(k)
def parts(code):
    a,b,k=code
    return a,b,int(k)
def marked(a,b):
    return int(a in marks)+int(b in marks)
def exists(a,b,k):
    j=marked(a,b)
    if k==0: return True
    if k==1: return j<=1
    if k==2: return j<=1 and key(a,b,k)!='FQ2'
    if k==3: return j==0
    if k==4: return j==0 and 'B' in (a,b)
    return k==5 and a==b=='B'
families=[(a,b,k) for a in letters for b in letters for k in range(6) if exists(a,b,k)]
allkeys=sorted(set(key(*z) for z in families))
assert len(families)==126 and len(allkeys)==71
def level(a,b,k):
    j=int(a=='B')+int(b=='B')
    return [0,53,99+2*j if marked(a,b) else 103,147+2*j,191+2*j,241][k]
def W(a,b,k):
    return 8+weight[a]+weight[b]+level(a,b,k)
def V(a,b,k):
    return 4+old.w(a)+old.w(b)+[0,22,41 if marked(a,b) else 44,63,82,100][k]
def mu(a,b,k):
    if k==2 and marked(a,b): return 18
    return 17 if k==5 else 15
def minimum(a,b,k):
    base=19*(V(a,b,k)+1)-8*W(a,b,k)
    return min(base+8*s+19*t for s in range(5) for t in range(4)
               if base+8*s+19*t>=mu(a,b,k))
def ell(a,b):
    return old.floor(a,b,0)
def need(a,b,k,m,n):
    return m,n,old.bit(a),old.bit(b),old.d(a)+old.d(b)+k
def anchor(a,b,k):
    if k==0: return a+b
    if b in marks and a in 'FB':
        return ('DC' if k==1 else 'HE')['FB'.index(a)]+b
    return {'FF1':'FD','FF2':'DD','FF3':'DH','FB1':'FC','FB2':'CD',
            'FB3':'CH','FB4':'EH','BB1':'BC','BB2':'CC','BB3':'CE',
            'BB4':'EE','BB5':'EG'}[key(a,b,k)]
def cite(goal,source):
    if len(source)==2 and source.isalpha():
        m,n=goal[:2]
        assert old.valid(*source,m,n),(goal,source)
        assert old.supports(old.state(*source,m,n),goal)
    else:
        old.cite(goal,source)

extras={'FR2':[(12,26,2009)],'FT2':[(12,24,1854)],'BP2':[(13,29,2254)],
        'BQ2':[(14,30,2330),(17,35,2488)],'BR2':[(13,27,2142)],
        'BS2':[(11,24,1780)],'BT2':[(13,25,1997)],'BU2':[(11,22,1596)]}
omissions=defaultdict(list)
for code in allkeys:
    a,b,k=parts(code)
    e,f=anchor(a,b,k)
    assert old.start(e,f)==15 and ell(e,f)==ell(a,b)
    assert 4+old.w(e)+old.w(f)==V(a,b,k)
    assert old.supports(old.state(e,f,15,30),need(a,b,k,15,30))
    for m in range(13 if marked(a,b)==2 else 7,mu(a,b,k)):
        for n in range(m+ell(a,b),(31*m+W(a,b,k))//19+1):
            if old.valid(e,f,m,n): continue
            ref=next((ref for u,v,ref in extras.get(code,[]) if (u,v)==(m,n)),None)
            if ref: cite(need(a,b,k,m,n),str(ref))
            else: omissions[code].append((m,n,31*m+W(a,b,k)-19*n))
assert sum(map(len,omissions.values()))==39

table={}
for line in (root/'cuts.txt').read_text().splitlines():
    name,num,*s=line.split()
    assert len(s) in (4,6) and (name,int(num)) not in table
    table[name,int(num)]=list(zip(s[::2],s[1::2]))
def spec(a,b,k,i):
    if a in marks:
        if (a,i) in table: return a
        return a+str(k) if b in 'FB' and (a+str(k),i) in table else ''
    name=a+str(k)
    for g in (name,name+('m' if b in marks else 'u'),name+b):
        if (g,i) in table: return g
    return ''
def cut(t):
    x,c,y,h=re.fullmatch(r'(\d+)([/∗*])(\d+)_(\d+)',t).groups()
    return int(x),int(y),int(c!='/'),int(h)
def exchange(a,i,j,entry):
    text,refs=entry
    if text=='>':
        assert a in 'FB' and (i,j)==(5,8)
        return (0,0,'PQ'['FB'.index(a)],-1)
    g=text[0] if text[0] in '<>' else ''
    l=old.bit(a)
    X=Y=0
    d=old.d(a)
    pieces=text.lstrip('<>').split('+')
    assert len(pieces)==len(refs.split('+'))
    for pos,(c0,ref) in enumerate(zip(pieces,refs.split('+'))):
        x,y,c,h=cut(c0)
        assert x+y>c and (not c or min(x,y)>0)
        if g:
            assert i<=x and j<=y and a in 'FB' and len(pieces)==1
            u,v=((l[0],i,j),(c,0,0)) if g=='>' else (l,(c,x+1-i,y+1-j))
            l=(c,0,0)
        else:
            u,l=old.carry(l,x,y,c)
            v=(c,0,0)
        cite((x,y,u,v,h),ref)
        X+=x
        Y+=y-c
        d+=c-h-int(pos>0)
    z=next(t for t in letters if old.bit(t)==l)
    return X,Y,z,d-old.d(z)

removals=dict(zip(marks,[('3*9_2','55'),('7*15_2','554'),('3*7_1','.'),
                         ('1*4_1','.'),('3*5_0','.'),('1*2_0','.')]))
for b,entry in removals.items():
    x,y,t,g=exchange(b,0,0,entry)
    assert t=='B' and g==1
used=set()
checks=defaultdict(list)
def specific(a,b,k,i,group):
    used.add((group,i))
    words=table[group,i]
    x,y,c,_=cut(words[0][0].split('+')[0])
    u,v,_,_=cut(words[1][0].split('+')[0])
    assert x<i<=u
    assert (v<=y-c if len(words)==2 else v==y-c+1)
    for token in words:
        X,Y,z,g=exchange(a,i,v,token)
        j=k+g
        r=b
        if not exists(z,b,j):
            assert b in marks and (z=='B' and j==3 or z=='F' and j==2 and b=='Q')
            xx,yy,_,_=exchange(b,0,0,removals[b])
            X+=xx
            Y+=yy
            r='B'
        assert exists(z,r,j)
        delta=19*Y-31*X+W(z,r,j)-W(a,b,k)
        assert delta>=0,(a,b,k,i,token,z,r,j,delta)
        checks[group,i,token[0]].append((delta,X,Y,z,r,j))
        yield X,Y,z,r,j

def rounds(a,k,i):
    if k==0 or (k==1 and (31*i+weight[a]-4)%19<=13):
        return 0,1,-4,49
    if k==1: return 1,2,49,97 if a in marks else 99
    if k==2 and a in marks: return 1,2,47,97
    if k in (2,3): return 1,2,49,99
    if k==4: return (2,3,95,145) if a=='F' else (2,3,97,147)
    return 2,4,99,191

# Explicit prefix citations from page 9. A dot uses an elementary fact.
smallrefs={}
for row in """
F0 2.3:. 3.4:. 4.6:. 6.9:.
F1 1.4:. 2.5:. 3.7:. 5.10:. 6.12:.
B0 3.4:. 4.5:. 6.8:.
B1 2.5:. 3.6:. 5.10:129 6.11:.
B2 2.7:. 5.12:. 6.14:.
B3 6.16:569
P0 6.12:292
P1 5.13:301 6.15:486
P2 5.16:498 6.17:671
Q0 6.11:239
Q1 5.12:242 6.14:425
Q2 5.15:431 6.17:671
R0 6.10:174
R1 5.11:180 6.13:346
R2 5.14:358 6.15:486
S0 5.9:102 6.10:173
S1 4.10:108 5.11:179 6.13:345
S2 4.12:188 5.14:356
T0 6.8:98
T1 5.9:103 6.11:217
T2 5.12:227 6.13:345
U0 4.5:. 5.7:47 6.8:.
U1 3.6:. 4.8:. 5.9:. 6.11:215
U2 3.9:57 4.10:107 5.12:225 6.13:344
""".strip().splitlines():
    label,*refs=row.split()
    for word in refs:
        xy,ref=word.split(':')
        x,y=map(int,xy.split('.'))
        smallrefs[label[0],int(label[1]),x,y]=ref
smallused=set()
def ordinary(a,b,k,i):
    p,q,J,K=rounds(a,k,i)
    low=(31*(i-1)+weight[a]+K)//19
    high=(31*i+weight[a]+J)//19
    assert low>high
    for x,y,j in ((i-1,low,q),(i,high,p)):
        assert exists(a,'B',j) and exists('B',b,1+k-j)
        assert y>=x+ell(a,'B') or x<7
        assert old.bit(a)[1]<=x and old.bit(a)[2]<=y
        assert 19*y-31*x<=W(a,'B',j) and 19*(y-1)-31*x+W('B',b,k+1-j)>=W(a,b,k)
        if x<7:
            goal=need(a,'B',j,x,y)
            cite(goal,smallrefs[a,j,x,y])
            smallused.add((a,j,x,y))
        else:
            assert (x,y,31*x+W(a,'B',j)-19*y) not in omissions.get(key(a,'B',j),[])
        yield x,y-1,'B',b,k+1-j
incidents=[]
bounds=defaultdict(list)
for a,b,k in families:
    for i in range(1,38):
        g=spec(a,b,k,i)
        for x,y,z,r,j in specific(a,b,k,i,g) if g else ordinary(a,b,k,i):
            u=max(minimum(a,b,k),2*i-1)-x
            delta=19*y-31*x+W(z,r,j)-W(a,b,k)
            assert u>=(13 if marked(z,r)==2 else 7) and delta>=0
            bound=5*max(15,2*i-1)+V(a,b,k)+1-8*(y-x+ell(z,r))
            assert bound>=-7
            bounds[key(z,r,j)].append((u,delta,a,b,k,i,x))
            if i>18: assert u>=18
            for s,t,l in omissions.get(key(z,r,j),[]):
                if s>=u and l>=delta:
                    incidents.append((a,b,k,i,s+x,t+y,z,r,j,s,t))
assert smallused==set(smallrefs)
assert used==set(table) and len(table)==127
# Page 7. Check both lists of minima against the displayed values.
excluded={'FF0':16,'FF2':15,'FF3':16,'FB1':9,'FB3':11,
          'BB1':10,'BB2':9,'FP2':16,'FS2':14,'FU2':14}
for name,u in excluded.items():
    assert min(t[0] for t in bounds[name])==u>max(t[0] for t in omissions[name])
pairs={'FB0':([(11,4)],[(13,19)]), 'FB4':([],[(12,8)]),
       'BB0':([(11,4),(14,2)],[(14,19)]), 'BB4':([(10,12)],[(12,17)]),
       'BB5':([],[(11,13)])}
for b in 'PRT':
    pairs['B'+b+'2']=([(10,1)],[(11,1),(16,0)])
for b in 'SU':
    pairs['B'+b+'2']=([(8,4),(9,3),(10,1)],[(10,9),(11,1),(14,0)])
assert set(omissions)==set(excluded)|set(pairs)
for name,cols in pairs.items():
    last=max(t[0] for t in omissions[name])
    for column,expected in enumerate(cols):
        points={(u,d) for u,d,a,b,k,i,x in bounds[name]
                if u<=last and bool(spec(a,b,k,i))==column}
        assert expected==sorted((u,d) for u,d in points
            if not any(v<=u and e<=d and (v,e)!=(u,d) for v,e in points))
repairs={'P':(19,37,2432),'R':(19,35,2382),'S':(17,32,2171),
         'T':(19,33,2315),'U':(17,30,2047)}
assert Counter((a,b,k,i,m,n) for a,b,k,i,m,n,*_ in incidents)==Counter(
    ('F',b,1,3,m,n) for b,(m,n,_) in repairs.items())
for b,(m,n,ref) in repairs.items():
    for x,y,h,pr,sr in [(2,6,1,'9',str(ref)),(3,5,0,'.','D'+b)]:
        cite((x,y,old.bit('F'),old.bit('F'),h),pr)
        cite(need('F',b,1-h,m-x,n-y),sr)
print('31/19 extension:',len(allkeys),'families,',len(used),'special rows,',
      len(incidents),'uses of an omitted suffix, all repaired')
