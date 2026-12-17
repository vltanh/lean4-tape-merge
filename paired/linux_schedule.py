"""Explore the fixed binary merge tree of Linux list_sort. No kernel required."""
import sys

def frontier(m):
    return (13*m+6)//8 - int(m in {7,9,10,12,15})

def certified(a,b):
    m,n=sorted((a,b))
    return n<=frontier(m)

def spine(n):
    """Final folds, root first. The other merges are of equal-sized runs."""
    while n>1:
        p=1<<((2*n//3).bit_length()-1)
        yield p,n-p
        n-=p

def stream(limit):
    """Simulate the merge count with run lengths, newest first."""
    pending=[]
    for count in range(limit):
        k=0
        while count>>k & 1:k+=1
        if count>>k:
            assert pending[k]==pending[k+1]==1<<k
            pending[k:k+2]=[2<<k]
        pending.insert(0,1)
        right=pending[0]
        folds=[]
        for p in pending[1:]:
            folds.append((p,right))
            right+=p
        assert right==count+1
        yield count+1,folds[::-1]

offsets={-22,-11,-6,-5,-3,-2,-1,0,1,2,3,5,10}
def full(n):
    return all(certified(a,b) for a,b in spine(n))

def test():
    for n,folds in stream(65536):
        assert folds==list(spine(n))
        if n>=96:
            power=2*folds[0][0]
            assert full(n)==(n-power in offsets)
    assert sorted(n-128 for n in range(96,192) if full(n))==sorted(offsets)
    for p in (128,256,512):
        for z in offsets:
            assert certified(p,p+z)
            assert not certified(p,p//2+z)
            assert not certified(p,2*p+z)
    print('Direct counter simulation passed for n=1..65536.')
    print('Certified offsets from the central power of two for n >= 96:',sorted(offsets))

if __name__=='__main__':
    test()
    for arg in (sys.argv[1:] or ['336','522']):
        n=int(arg)
        if n<=0:raise ValueError('expected positive input length')
        print('Input',n,'all nodes certified:',full(n))
        for a,b in spine(n):
            verdict='optimal' if certified(a,b) else 'unresolved by this test'
            print(f'  {a:6} + {b:6}    tape worst case {a+b-1:6}    {verdict}')
