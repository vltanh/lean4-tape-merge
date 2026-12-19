import re

# private bit, two ranks (zero for no mark), deficit, weight, offset, terminal bit
ends = {
    "F": (0, 0, 0, 0, 0, 0, 0),
    "B": (1, 0, 0, 0, -5, 0, 1),
    "C": (1, 0, 0, 1, 17, 0, 1),
    "D": (0, 0, 0, 1, 22, 0, 0),
    "P": (0, 5, 8, 2, 22, 5, 0),
    "Q": (1, 5, 8, 2, 17, 5, 1),
    "R": (0, 5, 6, 1, 6, 3, 0),
    "S": (1, 3, 3, 1, 8, 2, 1),
    "T": (0, 5, 4, 0, -10, 1, 1),
    "U": (0, 3, 1, 0, -8, 0, 1),
    "E": (1, 0, 0, 2, 36, 0, 1),
    "H": (0, 0, 0, 2, 41, 0, 0),
    "G": (1, 0, 0, 3, 54, 0, 1),
}
# Table in Sections 5 and 6. A plus sign introduces the voluntary cut.
rows = """
F 1 0/1_0F 1*1_0C
F 5 4/7_0F 5*7_0C
F 10 9*17_1B 11*17_0C <11*17_0C
F 13 12*22_1B 13*20_0C
B 1 0/1_0F 1/1_0F
B 2 1*4_1B 2*3_0C
B 5 4*8_1B 5/8_0F <6*8_0C
B 11 10*18_1B 12*18_0C <12*18_0C
B 14 13*23_1B 14*21_0C
C 1 0/1_0D 1/1_0D
C 2 1*4_1C 2*3_0E
C 4 3*7_1C 4/6_0D
C 5 4*8_1C 5/8_0D >Q
C 8 6/12_1F 8*12_0E
D 1 0/1_0D 1*1_0E
D 2 1*4_1C 2*3_0E
D 3 2/6_1F 3*5_0E
D 4 3*7_1C 4*6_0E
D 5 4/7_0D 5*8_0E >P
D 6 5*10_1C 6*9_0E
D 7 6*12_1C 7*11_0E
E 1 0/1_0H 1/1_0H
E 2 1*4_1E 2*3_0G
E 3 1/4_1D 3*4_0G
E 4 3*7_1E 4/6_0H
E 5 4*10_2C 5/8_0H
E 6 4*10_2C 6*9_0G
H 1 0/1_0H 1*1_0G
H 2 1*4_1E 2*3_0G
H 3 2/6_1D 3*5_0G
H 4 2/6_1D 4*6_0G
H 5 4/9_1D 5*8_0G
H 6 4/9_1D 6/10_0H >8*17_2C
H 7 6*12_1E 7*11_0G
H 8 6*14_2C 8/13_0H
G 1 0/2_1H 1*3_1G <1*3_1G
G 2 1/4_1H 2*5_1G <3*6_1G
G 3 2*7_2E 3*6_1G
G 4 3/9_2D 4*8_1G
G 5 3/9_2D 5*10_1G <6*11_1G
G 6 5*12_2E 6*11_1G
G 7 5*14_3C 7*13_1G
G 9 7/16_2D 9*16_1G
P 1 0/2_1R 1*2_0+3/7_1D
P 2 1/4_1+3*5_0C 2/4_0+2/4_0D
P 3 2*9_3B 4/8_1D
P 4 3*9_2C 4/8_1D
P 5 4/11_2F 5*11_2C
Q 1 0/2_1R 1*2_0+3/7_1D
Q 2 1*4_1+3*7_1C 2/3_0+2/6_1F
Q 3 2*9_3B 4/8_1D
Q 4 3/9_2F 4/8_1D
Q 5 4/10_2F 5*10_2C
R 1 0/2_1T 1*2_0+3*7_1C
R 2 1/4_1+3*5_0B 2*4_1S
R 3 2/6_1F 4/6_0D
R 4 3*7_1C 4/6_0D
R 5 4/9_1F 5*9_1C
S 1 0/2_1U 1*2_0+1*4_1C
S 2 1*4_1C 2/3_0D
S 3 2/5_1F 3*5_1C
T 1 0/1_0+3*5_0B 1*1_0+3*7_1B
T 2 1/2_0+3*5_0B 2*2_0S
T 3 2/4_0F 3/4_0F
T 4 3/5_0F 4*5_0C
T 5 4/7_0F 5*7_0C
U 1 0/1_0F 1/1_0F
U 2 1/2_0F 2*2_0C
U 3 2/4_0F 3*4_0C
"""
def ck(m,n,a,b):
 if min(m,n)==0:
  if m+n==0 or a[1] or b[1] or not n and(a[0]or b[0]):return 99
  return m+n-1
 if m<a[1]+b[1]or n<max(a[2]+b[2],a[0]+b[0],a[2]+b[0],b[2]+a[0]):return 99
 if a[1]or b[1]:
  if b[1]:a,b=b,a
  assert not b[1]
  if n==m+1 and a[1]>a[2]:return 0
  if n==m and a[0]+b[0]<=1 and a[1]>=a[2]+2:return 0
  if a[1]>=2 and a[2]<=1:
   if (m,n)==(6,8):return 0
   if not b[0]and (m,n) in [(3,5),(4,6),(5,7)]:return 0
  if a[1]>=2 and a[2]<=2:
   if not b[0] and (m,n)==(3,7):return 1
   return {(4,8):1,(5,9):1,(3,6):1,(4,7):1,(3,5):1,(2,4):1,(2,5):1,(2,6):2,(2,7):2}.get((m,n),99)
  return 99
 e=a[0]+b[0]
 if n==m+1 or (n==m and e<=1):return 0
 if n<m+(e==2):return 99
 if m==1 and n in (2,3,4,5,6,8):return n-{2:2,3:2,4:3,5:3,6:3,8:4}[n]
 if n==m+2 and m>=6:return 0
 if ((m,n)in [(2,4),(4,7)]and e==0 or (m,n) in [(3,5),(5,8)]and e<=1 or (m,n) in [(6,8),(6,9)]):return 0
 if (m,n)==(3,7):return 1
 z=5*n-8*m
 if z<=2-3*e and not(e==2 and m==5 and n==7):return 0
 if z<=(12 if e<2 else 9):return 1
 if z<=22 and (m,n)not in [(1,6),(3,9)]:return 2
 if (m,n) in [(2,9),(3,10),(4,12)]:return 3
 return 99

from pathlib import Path
from itertools import combinations_with_replacement
from collections import defaultdict, Counter
if not __debug__:
    raise RuntimeError("Assertions must be enabled")
root = Path(__file__).resolve().parent
data = defaultdict(list)
for line in (root/'deductions.txt').read_text().splitlines():
    if line.startswith('['):
        section = line[1:-1]
    else:
        data[section].append(line.split())

order = ''.join(ends)
def pair(a,b):
    return ''.join(sorted((a,b),key=order.index))
def bit(a):
    return ends[a][:3]
def d(a):
    return ends[a][3]
def w(a):
    return ends[a][4]
def o(a):
    return ends[a][5]
def t(a):
    return ends[a][6]
def count(a,b):
    return int(bit(a)[1]>0)+int(bit(b)[1]>0)
def start(a,b):
    return 19 if a in 'HG' and b in 'HG' else 15
def floor(a,b,m):
    return m+o(a)+o(b)+t(a)*t(b)
def slack(a,b,m,n):
    return 13*m+4+w(a)+w(b)-8*n
def threshold(a,b,m):
    return (8 if m<19 else 2) if count(a,b) else 5
def state(a,b,m,n):
    return (m,n,bit(a),bit(b),d(a)+d(b))
def label(word):
    assert word[0] in 'FB'
    return ('FB'.index(word[0]),*(map(int,word[1:].split('.')) if len(word)>1 else (0,0)))
def prior(z):
    m,n,a,b,h=z
    return m+n,-int(a[1]>0)-int(b[1]>0),2-a[0]-b[0]
def stronger(a,b):
    return a[0]>=b[0] and (b[1]==0 or (0<a[1]<=b[1] and a[2]>=b[2]))
def supports(x,z):
    m,n,a,b,h=z
    u,v,p,q,k=x
    return (u,v)==(m,n) and k<=h and (
        (stronger(p,a) and stronger(q,b)) or (stronger(p,b) and stronger(q,a)))
def feasible(z):
    m,n,a,b,h=z
    assert m+n and min(m,n,h)>=0
    assert m>=a[1]+b[1] and n>=max(a[2]+b[2],a[0]+b[2],a[2]+b[0],(a[0]+b[0] if m else max(a[0],b[0])))
    for l in (a,b):
        assert l[0] in (0,1) and (l[1]==l[2]==0 or min(l[1:])>0)
lines={}
refs=Counter()
def cite(z,source,parent=None):
    feasible(z)
    m,n,a,b,h=z
    refs['all']+=1
    if source in ('.','a'):
        assert ck(m,n,a,b)<=h<99,(z,source)
        return
    if source.isdigit():
        fact=lines[source]
    else:
        r,s=source
        assert m>=start(r,s) and floor(r,s,m)<=n and slack(r,s,m,n)>=0
        fact=state(r,s,m,n)
    assert supports(fact,z),(fact,z,source)
    if parent:
        assert prior(fact)<prior(parent),(fact,parent)

def carry(a,x,y,c):
    e,i,j=a
    if i<=x:
        assert j<=y
        return a,(c,0,0)
    if j<=y-c:
        return (e,0,0),(c,0,0)
    return (e,0,0),(c,i-x,j-y+c)

def split(z,word,vol=0,pos=None):
    m,n,a,b,h=z
    x,op,y,k,p,q=re.fullmatch(r'(\d+)([/*])(\d+)\.(\d+)\^([^,]+),(.+)',word).groups()
    x,y,k,c=int(x),int(y),int(k),int(op=='*')
    u,v=m-x,n-y+c
    assert 0<=x<=m and 0<=y<=n and min(u+v,x+y)>c
    if c:
        assert min(x,y,u,v)>0
    if pos:
        i,j,g=pos
        assert i<=x and j<=y and not a[1] and u>=b[1] and v>=b[2]
        l,r=((a[0],i,j),(c,0,0)) if g=='>' else (a,(c,x+1-i,y+1-j))
        s,f=(c,0,0),b
    else:
        l,s=carry(a,x,y,c)
        f,r=carry(b,u,v,c)
    cite((x,y,l,r,k),p,z)
    cite((u,v,s,f,h+c-k-vol),q,z)
    return x,y,c

def proof(z,words,one=None):
    feasible(z)
    m,n,a,b,h=z
    if words[0].startswith('V'):
        assert len(words)==1
        split(z,words[0][1:],1)
        return
    target=[one] if one else range(1,1+((m+1)//2 if a==b else m))
    def fresh(i,j):
        return not ((i>=a[1] and j<=a[2]) or (m+1-i>=b[1] and n+1-j<=b[2]))
    missing={(i,j) for i in target for j in range(1,n+1) if fresh(i,j)}
    if not one:
        assert missing or h>=m+n-1
    for token in words:
        if '=' in token:
            if one:
                indices=[one]
            else:
                interval,token=token.split(':')
                limits=list(map(int,interval.split('-')))
                indices=range(limits[0],limits[-1]+1)
            low,high=token.split('=')
            for i in indices:
                if low!='-':
                    x,y,c=split(z,low)
                    assert x<i
                    missing.difference_update((i,j) for j in range(1,y-c+1))
                if high!='-':
                    x,y,c=split(z,high)
                    assert i<=x
                    missing.difference_update((i,j) for j in range(y+1,n+1))
        else:
            i,j,flip,g,rest=re.fullmatch(r'(\d+)\.(\d+)(~?)([<>])(.+)',token).groups()
            i,j=int(i),int(j)
            assert 1<=i<=m and 1<=j<=n
            missing.discard((i,j))
            if rest.startswith('^'):
                assert not flip
                if g=='>':
                    assert not a[1]
                    fact=(m,n,(a[0],i,j),b,h+1)
                else:
                    assert not b[1]
                    fact=(m,n,a,(b[0],m+1-i,n+1-j),h+1)
                cite(fact,rest[1:],z)
            elif flip:
                split((m,n,b,a,h),rest,pos=(m+1-i,n+1-j,g))
            else:
                split(z,rest,pos=(i,j,g))
    assert not missing,(z,words,missing)

for num,m,n,left,right,h,*words in data['Lines']:
    assert int(num)==len(lines)+1
    z=(int(m),int(n),label(left),label(right),int(h))
    proof(z,words)
    lines[num]=z
print(len(lines),'numbered deductions')
remove=dict(P=(4,9,0,1,'F','72'),Q=(4,10,1,2,'B','.'),
            R=(4,7,0,0,'F','.'),S=(1,4,1,1,'B','.'),
            T=(3,5,1,0,'B','.'),U=(1,2,1,0,'B','.'))
for a,(x,y,c,h,z,source) in remove.items():
    e,r,s=bit(a)
    assert r>x and s<=y-c and h==d(a)+c-1 and y-c-x==o(a) and t(a)==c
    assert bit(z)==(c,0,0) and w(a)-w(z)+13*x-8*(y-c)==2
    cite((x,y,(e,0,0),(c,0,0),h),source)

short={}
for ab,l,v,*why in data['Short']:
    a,b=ab
    m=int(l)
    n=int(v)
    assert n==floor(a,b,m)
    for word in why:
        name,_,times=word.partition(':')
        for _ in range(int(times or 1)):
            assert (ab,m,n) not in short
            short[ab,m,n]=name
            n+=1
    assert -8<=slack(a,b,m,n)<0
expected={(a+b,m,n) for a,b in combinations_with_replacement(ends,2)
          for m in range(13 if count(a,b)==2 else 7,start(a,b))
          for n in range(floor(a,b,m),slack(a,b,m,0)//8+1)}
assert short.keys()==expected
def valid(a,b,m,n):
    if n<floor(a,b,m) or slack(a,b,m,n)<0:
        return False
    return m>=start(a,b) or short.get((pair(a,b),m,n),'-')!='-'
holes=[]
for (ab,m,n),name in short.items():
    a,b=ab
    z=state(a,b,m,n)
    feasible(z)
    if name=='-':
        holes.append((ab,m,n))
    elif name[0] in 'lrxy':
        if name[0] in 'ry':
            a,b=b,a
        if name[0] in 'lr':
            x,y,c,_,r,_=remove[a]
        else:
            assert a=='G'
            x,y,c,r=0,1,0,'H'
        u,v=m-x,n-y+c
        assert u>=bit(b)[1] and v>=bit(b)[2]
        if name[1:]:
            cite(state(r,b,u,v),name[1:],z)
        else:
            assert valid(r,b,u,v)
    else:
        cite(z,name)
print(len(short)-len(holes),'short deductions,',len(holes),'omissions')

special={(a,int(i)):moves for a,i,*moves in map(str.split,rows.strip().splitlines())}
regular={a:entries for a,*entries in data['Regular']}
proofs={(name[0],int(name[1:])):entries for name,*entries in data['Special']}
assert len(special)==69 and special.keys()==proofs.keys()
def readcut(word):
    x,op,y,h=re.fullmatch(r'(\d+)([/*])(\d+)_(\d+)',word).groups()
    return int(x),int(y),int(op=='*'),int(h)
def route(a,i,word,source,gap):
    z=word[-1]
    if gap:
        g=word[0]
        word=word[1:]
    if len(word)==1:
        assert gap and g=='>' and source=='>'+z
        assert bit(z)==(bit(a)[0],i,gap) and d(z)==d(a)+1 and w(z)==w(a)
        return None
    pieces=list(map(readcut,word[:-1].split('+')))
    evidence=source.split('+')
    assert len(evidence)==len(pieces)
    l=bit(a)
    X=Y=0
    deficit=d(a)
    for j,((x,y,c,h),ref) in enumerate(zip(pieces,evidence)):
        assert x+y>c and (not c or min(x,y)>0)
        if gap:
            assert not l[1] and x>=i and y>=gap and len(pieces)==1
            p,q=((l[0],i,gap),(c,0,0)) if g=='>' else (l,(c,x+1-i,y+1-gap))
            l=(c,0,0)
        else:
            p,l=carry(l,x,y,c)
            q=(c,0,0)
        cite((x,y,p,q,h),ref)
        X+=x
        Y+=y-c
        deficit+=c-h-int(j>0)
    delta=8*Y-13*X+w(z)-w(a)
    assert l==bit(z) and d(z)<=deficit and 0<=delta<=20
    assert X<=max(8,2*i-8) and (X<=14 or (a,i) not in special) and (not bit(z)[1] or X<=2)
    assert z not in 'HG' or X<=9
    return X,Y,z,delta
moves={}
mins=[]
for a in ends:
    lb=[]
    for i in range(1,16):
        if (a,i) in special:
            assert regular[a][i-1]=='-'
            table=special[a,i]
            evidence=proofs[a,i]
        else:
            p,g=((13*i+w(a)-h)//8 for h in (2,1))
            table=[f'{i-1}*{g+1}_{d(a)+1}B',f'{i}*{p}_{d(a)}C']
            evidence=regular[a][i-1].split('/')
            assert bit(a)[1]<=i-1 and bit(a)[2]<=p
        x,y,c,h=readcut(table[0].split('+')[0].rstrip(order))
        u,v,_,_=readcut(table[1].split('+')[0].rstrip(order))
        assert x<i<=u and v<=y-c+1 and len(table)==len(evidence)==2+int(v==y-c+1)
        moves[a,i]=[]
        for j,(word,source) in enumerate(zip(table,evidence)):
            r=route(a,i,word,source,v if j==2 else None)
            if r:
                X,Y,z,delta=r
                moves[a,i].append(r)
                lb.append(5*max(15,2*i-1)+w(a)-8*(Y-X+o(z)+t(z)))
    mins.append(min(lb))
print('Minimum margins',mins)
assert min(mins)>18

# Reconstruct each possible use of an omitted suffix by inverting its cut.
back=defaultdict(list)
for ab,u,v in holes:
    for z,b in sorted(set([ab,ab[::-1]])):
        for (a,i),options in moves.items():
            for X,Y,r,delta in options:
                if r!=z:
                    continue
                m,n=u+X,v+Y
                if m<start(a,b) or 2*i>m+1 or (2*i==m+1 and a+b!=pair(a,b)):
                    continue
                if n<floor(a,b,m) or not 0<=slack(a,b,m,n)<threshold(a,b,m):
                    continue
                back[a+b,m,n,i].append(f'{z+b}.{u}.{v}')
inverse=defaultdict(list)
for index,(ab,l,j,k,suffix,*words) in enumerate(data['Escape'],1):
    m,n,i=int(l),int(j),int(k)
    a,b=ab
    assert sorted(suffix.split('/'))==sorted(back.pop((ab,m,n,i)))
    for text in suffix.split('/'):
        zb,u,v=text.split('.')
        inverse[pair(*zb),int(u),int(v)].append(f'{zb[0]}{a}{i}.{index}')
    proof(state(a,b,m,n),words,i)
assert not back
print(len(data['Escape']),'replacement rows,',sum(map(len,inverse.values())),'omitted suffix uses')
print(refs['all'],'citations checked')
if __name__=='__main__':
    import sys
    if '--index' in sys.argv:
        for ab,u,v in holes:
            print(ab,u,v,slack(*ab,u,v),*inverse[ab,u,v])
