"""Check the printed proof tables, using Python 3.10+ and no other data."""
from collections import defaultdict
from functools import cache
from pathlib import Path
import re

if not __debug__:
    raise SystemExit("Assertions must be enabled")
data = defaultdict(list)
for line in Path(__file__).with_name("tables.txt").read_text().splitlines():
    if line.startswith("["):
        section = line.strip("[]")
    else:
        data[section].append(line.split())

# bit, r, s, removal x, removal q=y-c, residual bit, removal cost
params = dict(F=(0,0,0,0,0,0,0), B=(1,0,0,0,0,1,0),
              P=(0,5,8,4,8,0,1), Q=(1,5,8,4,8,0,1),
              R=(0,5,6,4,6,0,0), S=(1,3,3,2,3,0,0),
              T=(0,5,4,4,4,1,-1), U=(0,3,1,2,1,1,-1))
ends = {a:v[:3] for a,v in params.items()}
def bit(c):
    return (c,0,0)
def label(name):
    if name in ends:
        return ends[name]
    assert name[0] in "FB"
    r,s = map(int,name[1:].split("."))
    assert r > 0 and s > 0
    return (int(name[0]=="B"),r,s)
def key(name):
    return (ends[name[0]],ends[name[1]],int(name[2:]))
def marked(a):
    return int(a[1]!=0)
def valid(m,n,a,b):
    if min(m,n)<0 or m+n==0:
        return False
    if min(m,n)==0:
        return not (a[1] or b[1] or (n==0 and (a[0] or b[0])))
    return m>=a[1]+b[1] and n>=max(a[2]+b[2],a[0]+b[2],b[0]+a[2],a[0]+b[0])

F,B = bit(0),bit(1)
rm = {ends[a]: (x,q,bit(t),h) for a,(_,_,_,x,q,t,h) in params.items()}
def mu(a,b):
    return max(1,a[1]+b[1])
def ell(a,b):
    x,q,l,_ = rm[a]
    y,r,t,_ = rm[b]
    return max(0,q-x)+max(0,r-y)+int(l==t==B and ends['U'] not in (a,b))

W,fix = {},{}
for name,w,*changes in data["Families"]:
    a,b,d = key(name)
    assert (a,b,d) not in W
    adj = dict(tuple(map(int,u.split("/"))) for u in changes)
    for m,n in adj.items():
        assert mu(a,b)<=m<=17 and (19*n<=31*m+int(w) or (a,b,d,m,n)==(F,F,0,2,4))
    for l,r in {(a,b),(b,a)}:
        W[l,r,d] = int(w)
        fix[l,r,d] = adj
def top(m,a,b,d):
    return fix[a,b,d].get(m,(31*m+W[a,b,d])//19)
def member(m,n,a,b,d):
    return (a,b,d) in W and m>=mu(a,b) and m+ell(a,b)<=n<=top(m,a,b,d)
assert W[F,F,0]==11 and fix[F,F,0]=={2:4,7:11,9:14,12:19,15:24}
assert all(top(m,F,F,0)>=31*m//19 for m in range(1,18))

aux = defaultdict(list)
for m,n,l,r,d,typ,*moves in data["Auxiliary"]:
    a,b = label(l),label(r)
    aux[int(m),int(n)].append((a,b,int(d),typ,moves))

def stronger(a,b):
    return a[0]>=b[0] and (not b[1] or (0<a[1]<=b[1] and a[2]>=b[2]))
@cache
def supported(m,n,a,b,d):
    if not valid(m,n,a,b):
        return False
    if not min(m,n):
        return d>=m+n-1
    if not (a[1] or b[1]) and d>=0 and (n==m+1 or n==m and a[0]+b[0]<=1):
        return True
    cost = d+marked(a)+marked(b)
    def ok(l,r,h):
        return h+marked(l)+marked(r)<=cost and stronger(l,a) and stronger(r,b)
    for l,r,h in W:
        if ok(l,r,h) and member(m,n,l,r,h):
            return True
    for l,r,h,_,_ in aux.get((m,n),[]):
        if ok(l,r,h) or ok(r,l,h):
            return True
    return False

# One end seen from its own side of a cut
def split(a,x,y,c):
    t,r,s = a
    if not r or r<=x:
        assert s<=y
        return a,bit(c),0
    if s<=y-c:
        return bit(t),bit(c),1
    return bit(t),(c,r-x,s-y+c),0
@cache
def parse(tok):
    x,sep,y,h = re.fullmatch(r'(\d+)([.*])(\d+)\.(-?\d+)',tok).groups()
    return int(x),int(y),int(sep=='*'),int(h)
def step(state,tok,how,i=0,j=0):
    m,n,a,b,d = state
    if how in ('<','>'):
        assert not a[1] and 1<=i<=m and 1<=j<=n
        if not tok:
            assert how=='>'
            child = m,n,(a[0],i,j),b,d
            assert valid(*child[:4])
            return child
    x,y,c,h = parse(tok)
    u,v = m-x,n-y+c
    assert 0<=x<=m and 0<=y<=n and x+y>c and u+v>c
    assert not c or (x and y and u and v)
    if how in ('<','>'):
        assert i<=x and j<=y and b[1]<=u and b[2]<=v
        if how=='>':
            l,r = (a[0],i,j),bit(c)
        else:
            l,r = a,(c,x+1-i,y+1-j)
        left,right,k = bit(c),b,d+c-1-h
    else:
        l,left,p = split(a,x,y,c)
        right,r,q = split(b,u,v,c)
        k = d+c+p+q-h-int(how=='V')
    assert supported(x,y,l,r,h), (state,tok,how,i,j,(x,y,l,r,h))
    assert valid(u,v,left,right), (state,tok,how,i,j,(u,v,left,right,k))
    return u,v,left,right,k
def reverse(st):
    m,n,a,b,d = st
    return m,n,b,a,d

def finite(st,typ,moves,only=None):
    m,n,a,b,d = st
    assert valid(m,n,a,b)
    if typ=='V':
        assert len(moves)==1 and supported(*step(st,moves[0],'V'))
        return
    assert typ=='R'
    cuts,pays = [],set()
    for t in moves:
        if '>' in t or '<' in t:
            rev,i,j,sgn,part = re.fullmatch(r'(~?)(\d+)\.(\d+)([<>])(.*)',t).groups()
            i,j = int(i),int(j)
            pays.add((i,j))
            child = (step(reverse(st),part,sgn,m+1-i,n+1-j) if rev
                     else step(st,part,sgn,i,j))
        else:
            child = step(st,t,'R')
            cuts.append(parse(t))
        assert supported(*child), (st,t,child)
    rows = [only] if only else range(1,1+((m+1)//2 if a==b else m))
    unresolved = False
    for i in rows:
        lo = a[2] if i>=a[1] else 0
        hi = n-b[2] if m+1-i>=b[1] else n
        unresolved |= lo<hi
        for x,y,c,h in cuts:
            if i>x:
                lo = max(lo,y-c)
            else:
                hi = min(hi,y)
        for j in range(lo+1,hi+1):
            assert (i,j) in pays, (st,i,j)
    if not only and not unresolved:
        assert m+n-1<=d+marked(a)+marked(b)
for (m,n),items in aux.items():
    for a,b,d,typ,moves in items:
        finite((m,n,a,b,d),typ,moves)
for m,n in ((18,30),(21,35)):
    assert any((a,b,d)==(F,F,0) for a,b,d,_,_ in aux[m,n])
    assert n==top(m,F,F,0)+1
print("Checked",len(data["Auxiliary"]),"auxiliary states")
exceptions = {}
for name,i,m,n,typ,*moves in data["Exceptions"]:
    a,b,d = key(name)
    m,n,i = int(m),int(n),int(i)
    st = m,n,a,b,d
    assert (st,i) not in exceptions and 1<=i<=(m+1)//2 and member(*st)
    exceptions[st,i] = typ,moves
    finite(st,typ,moves,i)
print("Checked",len(exceptions),"exceptional rows")

# Elementary reductions and the interior inequalities
def J(a,b,d):
    if (a,b,d-1) in W:
        return W[a,b,d-1]+1
    if not (a[1] or b[1]):
        return -80
    x,q,l,_ = rm[a]
    y,r,t,_ = rm[b]
    return W[l,t,0]+19*(q+r)-31*(x+y)+1
def H(i,a):
    return min(top(i,a,F,0),top(i-1,a,F,0) if i>1 else 1)
for a in (F,B):
    assert W[a,F,0]-18>=-25
    for m in range(1,21):
        assert 19*(top(m,a,F,0)-m)>=12*m-25 and (H(m,a)>=m or a==B and m==2)
assert supported(1,3,B,B,1)
for b in (F,B):
    for m in range(3,21):
        assert top(m-2,b,F,0)-1<=top(m-1,b,B,0)
    assert W[b,F,0]-31-19<=W[b,B,0]
for a,(x,q,t,h) in rm.items():
    if marked(a):
        c = t[0]
        assert split(a,x,q+c,c)==(bit(a[0]),t,1)
        assert supported(x,q+c,bit(a[0]),t,h+c)
for a,b,d in W:
    x,q,l,h = rm[a]
    y,r,t,k = rm[b]
    m = mu(a,b)
    n = m+ell(a,b)
    assert valid(m,n,a,b) and n>b[2] and a[1]!=1
    assert d>=h+k and m-x-y>=1 and n-q-r>=m-x-y+ell(l,t)
    if marked(a):
        assert m-x>=b[1] and n-q>=b[2] and valid(m-x,n-q,l,b)
    assert J(a,b,d)>=-109
def band(a,b,d,h):
    return (max(19*ell(a,B)-216,W[a,b,d]+19-W[B,b,d+1-h]),
            min(216+J(a,b,d)+19-19*ell(B,b),W[a,B,h]))
for a,b,d in W:
    k = d-rm[a][3]-rm[b][3]
    assert 0<=k<=5
    v = k//2+int(k==1 and marked(b))
    w = v+1+int(k==5)
    p,q = rm[a][3]+v,rm[a][3]+w
    L,U = band(a,b,d,p)
    l,u = band(a,b,d,q)
    assert U-L>=18 and u-l>=18 and u-L>=68
    case = 3 if k==2 and (marked(a) or marked(b)) else k+int(k>2)
    low,high,width,span = [(14,17,18,72),(68,68,19,73),(120,120,21,73),
                           (114,117,20,72),(164,168,19,71),(210,212,27,73),
                           (258,258,27,119)][case]
    Z = W[a,b,d]-W[a,B,rm[a][3]]-W[b,B,rm[b][3]]
    assert low<=Z<=high and min(U-L,u-l)>=width and u-L>=span
    assert L-19*ell(a,B)>=-64 and u-J(a,b,d)+19*ell(B,b)<=159
print("Checked",len(W),"oriented families in seven interior cases")
# A row template contains a lower and upper crossing cut and optionally one reply.
def decompose(t):
    first,sep,second = re.fullmatch(r'([^+~]*)(?:([+~])(.+))?',t).groups()
    return first,sep,second
def recipe(i,a,ts):
    low,high,paid = ts
    moves = []
    j = a[2] if i>=a[1] else 0
    if low!='-':
        x,y,c,h = parse(decompose(low)[0])
        assert x<i
        j = max(j,y-c)
        moves.append((low,'R',0))
    x,y,c,h = parse(decompose(high)[0])
    assert x>=i
    moves.append((high,'R',0))
    if paid!='-':
        assert paid[0] in ('<','>') and y==j+1
        moves.append((paid[1:],paid[0],y))
    else:
        assert j>=y
    return moves
def perform(st,i,action):
    tok,how,j = action
    part,sep,after = decompose(tok)
    def far(st,part):
        m,n,a,b,d = st
        x,y,c,_ = parse(part) if part else (0,0,0,0)
        assert m-x>=b[1] and n-y+c>=b[2], (st,part)
    far(st,part)
    middle = step(st,part,how,i,j)
    if sep:
        if sep=='~':
            middle = reverse(middle)
        far(middle,after)
        return step(middle,after,'V')
    return middle
@cache
def largest(a,b,d):
    return max(h for l,r,h in W if l==a and r==b and h<=d)
def tail(a,b,d,i,act):
    # At (37,55) all variable pieces are valid. Their two sizes only grow.
    # Check the far mark stays on the large piece at each operation.
    st = (37,55,a,b,d)
    tok,how,j = act
    part,sep,after = decompose(tok)
    for z,typ in ((part,how),(after,'V')):
        if z is None:
            break
        m,n,l,r,e = st
        x,y,c,_ = parse(z) if z else (0,0,0,0)
        assert r[1]<=m-x and r[2]<=n-y+c
        st = step(st,z,typ,i,j)
        if typ!='V' and sep=='~':
            st = reverse(st)
    m,n,l,r,e = st
    X,Y = 37-m,55-n
    f = largest(l,r,e)
    assert m>=19 and n>=m+ell(l,r) and W[a,b,d]+31*X-19*Y<=W[l,r,f], (a,b,d,i,act,st)
    return X,Y-X+ell(l,r)
def start(m,a,b,d,i):
    n = m+ell(a,b)
    if (a,b,d-1) in W:
        n = max(n,top(m,a,b,d-1)+1)
    if a[1] or b[1]:
        x,q,l,_ = rm[a]
        y,r,t,_ = rm[b]
        return max(n,q+r+top(m-x-y,l,t,0)+1)
    return max(n,m+2,H(i,a)+H(m+1-i,b)+1)
recipes = {k:(ends[a],int(i),ts) for k,a,i,*ts in data["Replies"]}
used,rows = set(),set()
maxX,maxD = 0,0
for name,*ids in data["Rows"]:
    a,b,d = key(name)
    rows.add((a,b,d))
    assert len(ids)==18
    for i,num in enumerate(ids,1):
        l,z,ts = recipes[num]
        assert (l,z)==(a,i)
        moves = recipe(i,a,ts)
        for act in moves:
            X,D = tail(a,b,d,i,act)
            maxX,maxD = max(maxX,X),max(maxD,D)
        for m in range(max(mu(a,b),2*i-1),37):
            low,high = start(m,a,b,d,i),top(m,a,b,d)
            # Check both endpoints of each run between exceptional n values.
            breaks = [n for n in range(low,high+1) if ((m,n,a,b,d),i) in exceptions]
            used.update(((m,n,a,b,d),i) for n in breaks)
            for bot,end in zip([low-1]+breaks,breaks+[high+1]):
                if end<=bot+1:
                    continue
                for act in moves:
                    pairs = []
                    for n in {bot+1,end-1}:
                        st = m,n,a,b,d
                        M,N,l,r,e = perform(st,i,act)
                        f = largest(l,r,e)
                        assert member(M,N,l,r,f), (st,i,act,(M,N,l,r,f))
                        pairs.append((M,N-n,l,r,f))
                    assert pairs[0]==pairs[-1]
assert rows==set(W) and used==set(exceptions)
print("Checked",len(recipes),"recipes and",18*len(rows),"row assignments")
print("Largest X and Y-X+ell:",maxX,maxD)

# The new hand induction. The number on a transition is g in d' = d - h_a + g.
code = {v:k for k,v in ends.items()}
profiles = defaultdict(list)
for tag,i,low,cl,high,ch,single,cs in (s.split() for s in
        Path(__file__).with_name("moves.txt").read_text().splitlines()):
    profiles[tag[:2],int(i)].append((tag[2:],(low,high,single),(cl,ch,cs)))
peel = dict(P="3*9.2",Q="7*15.1",R="3*7.1",S="1*4.1",T="3*5.0",U="1*2.0")
diff = defaultdict(list)
def fixed(st,i,act,ticket,tag):
    m,n,a,b,d = st
    M,N,l,r,e = perform(st,i,act)
    assert b==r
    cost,amount=ticket.split("/")
    g,A=int(cost[1:]),int(amount)
    assert code[l]==cost[0] and e==d-rm[a][3]+g
    assert 19*(n-N)-31*(m-M)==A
    assert M>=23 and (n-N)-(m-M)<=12 and N>=M+ell(l,r)
    bonus=0
    if (l,r,e) not in W:
        assert (r[1] and l==B and e==rm[r][3]+3) or (l==F and code[r]=='Q' and e==3)
        tail_st=step((M,N,r,l,e),peel[code[r]],'V')
        u,v,c,t,f=tail_st
        assert c==B and t==l and f==3-(l==F)
        bonus=19*(N-v)-31*(M-u)
        M,N,l,r,e=tail_st
    assert M>=18 and N>=M+ell(l,r)
    gap=W[a,b,d]-W[l,r,e]-bonus
    assert gap<=A
    diff[tag,cost].append((gap,A))
def regular(a,b,d,i,p,q):
    y=max(i+ell(a,B),(31*i+W[a,b,d]+19-W[B,b,d+1-p]+18)//19)
    Y=top(i-1,a,B,q)
    return (i>mu(a,B) and y<=top(i,a,B,p) and Y>y
            and 19*Y-31*(i-1)>=W[a,b,d]+19-W[B,b,d+1-q])
used_profiles=set()
for a,b,d in W:
    k=d-rm[a][3]-rm[b][3]
    tag=code[a]+(str(k) if not a[1] else '')
    p=rm[a][3]+k//2+int(k==1 and marked(b))
    q=p+1+int(k==5)
    for i in range(1,19):
        entries=[(flag,ts,marks) for flag,ts,marks in profiles.get((tag,i),[])
                 if flag in ('',code[b],'m' if marked(b) else 'u')]
        if not entries:
            assert regular(a,b,d,i,p,q),(tag,i,code[b],d)
            continue
        assert len(entries)==1
        flag,ts,marks=entries[0]
        used_profiles.add((tag+flag,i))
        for act,ticket in zip(recipe(i,a,ts),marks,strict=False):
            fixed((37,55,a,b,d),i,act,ticket,tag+flag)
assert len(used_profiles)==105
for (tag,cost),f in diff.items():
    assert max(gap for gap,A in f)<=min(A for gap,A in f)
print("Checked all",len(used_profiles),"uniform moves and",len(diff),"weight differences")

# A pair of monotone lower bounds and isolated upper corrections.
def minimumB(a,b):
    return max(1,a[2]+b[2],a[0]+b[2],b[0]+a[2],a[0]+b[0])

def line(a,b,d,i,num):
    m0=max(2*i-1,mu(a,b))
    mmin=m0
    dmin=ell(a,b)
    strikes=set()
    summ=[]
    for act in recipe(i,a,recipes[num][2]):
        tok,how,j=act
        part,sep,after=decompose(tok)
        st=37,55,a,b,d
        mm,nn,p,r,_=step(st,part,how,i,j)
        mmin=max(mmin,37-mm+mu(p,r))
        if sep:
            strikes.add(55-nn+minimumB(p,r))
        M,N,l,u,e=perform(st,i,act)
        X,Y=37-M,55-N
        mmin=max(mmin,X+mu(l,u))
        dmin=max(dmin,Y-X+ell(l,u))
        f=largest(l,u,e)
        delta=W[l,u,f]-W[a,b,d]-31*X+19*Y
        assert delta>=0
        summ.append((X,Y,l,u,f,delta))
    dmin=max([dmin]+[q-mmin for q in strikes])
    def G(m):
        return start(m,a,b,d,i)-m
    assert all(G(m)<=G(m+1) for m in range(m0,36))
    first=mmin
    while first<=36 and G(first)<dmin:
        first+=1
    bad=set()
    for m in range(m0,first):
        for n in range(m+G(m),top(m,a,b,d)+1):
            if m<mmin or n-m<dmin:
                bad.add((m,n))
    candidates=set()
    for X,Y,l,u,f,delta in summ:
        for s,v in fix[l,u,f].items():
            if s+X<mmin or s+X>36 or W[l,u,f]+31*s-19*v-18<=delta:
                continue
            m=s+X
            candidates.add(m)
            for n in range(max(m+G(m),m+dmin,Y+v+1),top(m,a,b,d)+1):
                bad.add((m,n))
    return m0,mmin,dmin,first,G(first),summ,sorted(candidates),sorted(bad)

claims={}
for name,*ids in data["Rows"]:
    a,b,d=key(name)
    for i,num in enumerate(ids,1):
        info=line(a,b,d,i,num)
        claims[name,i]=num,info
        for m,n in info[-1]:
            assert ((m,n,a,b,d),i) in exceptions,(name,i,m,n)
assert sum(len(t[-1]) for num,t in claims.values())==len(exceptions)
print("Exceptional positions recovered from the monotone lower bound and the upper corrections.")
