"""Print supporting references for each use of a row pattern."""
from pathlib import Path
import re
import check as proof

def corner_code(z):
    m,n,a,b,d=z
    if not a[1]:
        a,b=b,a
    e,r,s=a
    x=r-1
    for k in (0,1):
        for extra in (0,1):
            y=s+k+extra
            if x<k or y>n:
                continue
            h=proof.unmarked(x,y,e,k)
            if h+proof.unmarked(m-x,n-y+k,k,b[0])<=d+k-1:
                return f'K{k}{extra}.{h}'
    raise AssertionError(z)

def source(z,ref):
    m,n,a,b,d=z
    if ref=='K':
        return corner_code(z)
    if ref=='U':
        return 'U'+str(proof.rangecost(m,n,a[0]+b[0]))
    return ref

def refs(z,word):
    if word=='-':
        return '-'
    m,n,a,b,d=z
    x,y,k,h,r1,r2=proof.segment(z,word)
    u,v=m-x,n-y+k
    l,s=proof.carry(a,x,y,k)
    q,r=proof.carry(b,u,v,k)
    return source((x,y,l,r,h),r1)+','+source((u,v,s,q,d+k-h),r2)

guide="""TAPE MERGE THROUGH 31/19    /    Row references

For a numbered line with two strings, read L from the left and R from the
right. Each entry gives the row, the letter, then two pairs of references.
The first pair is for the low cut and the second is for the high cut.
The prefix comes first within a pair. A dash omits a cut.

.        Elementary bound in [A], section 10
U2       Ranges at deficit 2, with the required number of prescribed ends
K10.1    Section 11 with c = 1, epsilon = 0, prefix deficit 1
BC       Inequality (1) for the indicated endpoint types
116      Numbered line 116, allowing reversal and stronger hypotheses

K is read from the marked end of the child. See Inside for additional
replies. This sheet supplies references for the row strings only. The
other proofs give their cuts directly in the Lines table.

"""
out=[guide]
count=0
for num,m,n,left,right,d,code,*_ in proof.data['Lines']:
    if code=='K' or re.match(r'V[0-9]',code):
        continue
    z=proof.lines[num]
    u,v,a,b,h=z
    out.append(f'Line {num}    ({m},{n})    {left}  {right}    d={d}    {code}')
    for side,letters,state in zip('LR',code.split('/'),(z,(u,v,b,a,h))):
        if not letters:
            continue
        items=[]
        for i,t in enumerate(letters,1):
            low,high=proof.templates[i,t]
            items.append(f'{i}{t}  {refs(state,low)}  {refs(state,high)}')
            count+=1
        for start in range(0,len(items),3):
            out.append(f'  {side}    '+'      '.join(items[start:start+3]))
    out.append('')
assert count==sum(proof.frequency.values())
Path(__file__).with_name('references.txt').write_text('\n'.join(out).rstrip()+'\n')
print(count,'row references')
