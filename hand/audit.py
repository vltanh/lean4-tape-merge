"""Independent score audit at exact integral endpoints. Run from paired/."""
from itertools import product
from pathlib import Path
from functools import lru_cache

if not __debug__:
    raise RuntimeError("This audit requires assertions")
local = memoryview(Path("small.dat").read_bytes()).cast("b", shape=(28,53,2,2,987))
base = memoryview(Path("base.dat").read_bytes()).cast("b", shape=(56,136,46,46))
labels = [tuple(map(int,line.split())) for line in Path("table.txt").read_text().splitlines()[:46]]
names = {v[:3]: k for k,v in enumerate(labels)}
w = {}
for line in Path("../hand/weights.txt").read_text().splitlines():
    a,b,h,*values = map(int,line.split())
    assert h == labels[a][3]+labels[b][3] and h+len(values)==8
    for k,z in enumerate(values,h):
        w[a,b,k]=w[b,a,k]=z
A = sorted({p for p,q,d in w})
assert len(A)==16 and len(w)==2048
missing = -100000

def number(a,b):
    return int(a>1)+int(b>1)

def small_score(x,y,a,b):
    k = base[x,y,a,b]
    return missing if k==90 else x+y-1-k-number(a,b)

@lru_cache(maxsize=500000)
def bound(x,y,a,b):
    if x<26 or a not in A or b not in A:
        return missing
    if y<x+sum(max(0,labels[k][5]-labels[k][6]-labels[k][4]) for k in (a,b)):
        return missing
    for d in range(labels[a][3]+labels[b][3],8):
        if 19*y-31*x <= w[a,b,d]:
            return x+y-1-d-number(a,b)
    return missing

def split(m,n,a,b,x,y,c,large):
    """Classify each old public comparison in original coordinates."""
    u,v=m-x,n-y+c
    if x+y==0 or (c and (not x or not y)):
        return missing
    bit,r,s=labels[a][:3]
    last,t,f=labels[b][:3]
    if t: assert m+1-t>x and n+1-f>y-c
    j,k=bit,c
    if r:
        if r<=x:
            if s>y: return missing
            j=a
        elif s>y-c:
            k=names.get((c,r-x,s-y+c),-1)
    left = (bound if large else small_score)(x,y,j,c)
    return left + bound(u,v,k,b)

def pay(m,n,a,b,i,j,target):
    if a>1 or i>17 or j>29: return False
    if bound(m,n,names.get((a,i,j),-1),b)>=target: return True
    for x in range(i,28):
        for y in range(j,53):
            for c in (0,1):
                if y-c-x>25: continue
                pos=(i-1)*58+2*j
                d=min(local[x,y,a,c,pos-1],local[x,y,a,c,pos])
                if d!=90 and x+y-1-d + bound(m-x,n-y+c,c,b)>=target: return True
    return False

def voluntary(m,n,a,b,target):
    return a>1 and any(split(m,n,a,b,x,y,c,False)>=target
        for x,y,c in product(range(9),range(16),range(2)))

def audit(m,n,a,b,d):
    target=m+n-1-number(a,b)-d
    easy=voluntary(m,n,a,b,target) or voluntary(m,n,b,a,target)
    bit,r,s=labels[a][:3]
    for i in range(28 if easy else 1,47):
        lo=s if r and i>=r else 0
        hi=n
        if i<=27:
            cuts=product(range(max(0,i-2),i+3),range(max(0,31*i//19-6),31*i//19+7),range(2))
        else:
            cuts=((x,y,1) for x in (i-1,i) for y in range(31*x//19-6,31*x//19+10)
                  if -114<=19*y-31*x<=171)
        for x,y,c in cuts:
            if split(m,n,a,b,x,y,c,i>27)<target-1: continue
            if i<=x: hi=min(hi,y)
            else: lo=max(lo,y-c)
        for j in range(lo+1,hi+1):
            assert i<=27 and pay(m,n,a,b,i,j,target-1),(m,n,a,b,d,i,j)
    return easy

easy=0
for (a,b,d),v in w.items():
    # The endpoint is attained exactly. The other 18 choices only lose slack.
    m=next(x for x in range(120,139) if (31*x+v)%19==0)
    n=(31*m+v)//19
    assert 19*n-31*m==v
    easy+=audit(m,n,a,b,d)
print("Direct scores passed for",len(w),"ordered states with",easy,"voluntary cases")
print("All 19 interior row residues passed in each state")

# Exercise the actual block decompositions through 512, including short
# suffixes and cases that lie exactly on the outer ray. The unbounded
# argument is in the paper.
def block_test(m,n):
    excess=19*n-31*m
    c=11 if m>=16 else 5
    d=max(0,(8*(excess-c)+346)//347)
    target=m+n-1-d
    if m<26:
        assert small_score(m,n,0,0)>=target
        return
    k,r=divmod(d,8)
    if not k:
        assert bound(m,n,0,0)>=target
        return
    x,y=(37,80) if r else (30,64)
    score=small_score(x,y,0,1)
    m,n=m-x,n-y+1
    for _ in range(1,k):
        score+=small_score(36,78,1,1)
        m,n=m-36,n-77
    assert n>=m>=1
    score+=(small_score if m<26 else bound)(m,n,1,0)
    assert score>=target
count=0
for m in range(1,513):
    for n in range(m,77*m//36+1):
        block_test(m,n)
        count+=1
print("Savings bound passed for",count,"pairs of lengths through m = 512")
