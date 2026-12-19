"""Give one bound for each maximal child request and a map from every use to such a bound."""
from collections import Counter, defaultdict
from pathlib import Path
import re
import check as proof

def canonical(m,n,a,b,d):
    return (m,n,*sorted([a,b]),d)

def end(a):
    e,r,s=a
    return 'FB'[e]+(f'{r}.{s}' if r else '')

def desc(z):
    m,n,a,b,d=z
    return f'{m:2} {n:2}  {end(a):6} {end(b):6} {d}'

def corner(z):
    m,n,a,b,d=z
    if not a[1]:
        a,b=b,a
    e,r,s=a
    x=r-1
    for k in (0,1):
        for j in (s,s+1):
            y=j+k
            if x<k or y>n:
                continue
            h=proof.unmarked(x,y,e,k)
            if h+proof.unmarked(m-x,n-j,k,b[0])<=d+k-1:
                return f"K {x}{'/*'[k]}{y}.{h}"
    raise AssertionError(z)

def cite(z):
    m,n,a,b,d=z
    if not (a[1] and b[1]) and proof.ck(m,n,a,b)<=d:
        return '.'
    if not (a[1] or b[1]) and proof.rangecost(m,n,a[0]+b[0])<=d:
        return 'U'
    for t,id in proof.bylength[m,n]:
        if proof.supports(t,z):
            return id
    src=proof.getref(z,(m+1,n+1,a,b,d))
    return corner(z) if src=='K' else src

# At each length pair retain just the strongest requests, allowing reversal.
levels=defaultdict(list)
for z in proof.children:
    levels[z[:2]].append(z)
strong=[]
rep={}
for key in sorted(levels,key=lambda k:(sum(k),k)):
    rows=sorted(levels[key])
    top=[z for z in rows if not any(q!=z and proof.supports(q,z) for q in rows)]
    strong+=top
    for z in rows:
        rep[z]=next(q for q in top if proof.supports(q,z))
ids={v:f'{j:04d}' for j,v in enumerate(strong,1)}
counts=Counter()
for z,count in proof.children.items():
    counts[rep[z]]+=count
out=['''TAPE MERGE THROUGH 31/19    /    Child bounds for paired words and direct rows

I. Strongest requests at each pair of lengths, up to reversal
The ID in the first column is used only on this sheet. The last column cites
the proof in [A]. A bare numeral there is a line of Pairs or Other lines.
The two middle labels give the outer bits and any mark. Count includes all
weaker requests assigned to this one. The families have the same total
length as the request. Each is strictly shorter than the line using it.

.         Elementary fact, Section 10
U         Unmarked range at the given deficit and number of prescribed ends
K 3*5.0   Four cuts, read from the marked end, with prefix deficit 0
BC        Inequality (1) for the two types
116       Numbered line 116, allowing reversal or a stronger bound

ID     m  n  Left   Right  d  Count  Source''']
sources=Counter()
for z in strong:
    src=cite(z)
    sources['number' if src.isdigit() else 'K' if src.startswith('K ') else
            src if src in ('.','U') else 'type']+=1
    out.append(f'{ids[z]}  {desc(z)}  {counts[z]:5}  {src}')

def refs(z,word):
    if word=='-':
        return '    -    '
    m,n,a,b,d=z
    x,y,k,h,*_=proof.segment(z,word)
    u,v=m-x,n-y+k
    l,s=proof.carry(a,x,y,k)
    q,r=proof.carry(b,u,v,k)
    def lookup(state):
        hits[state]+=1
        bound=rep[state]
        assert proof.supports(bound,state)
        return ids[bound]
    return lookup(canonical(x,y,l,r,h))+','+lookup(canonical(u,v,s,q,d+k-h))

out.append('''
II. Map from row uses to Section I
Read each entry as row and letter, then two ID pairs, low cut then high cut.
Within each pair read prefix, suffix. A dash omits a cut. The printed
prefix citations in Patterns suffice for all paired words. Their IDs here
provide an independent route for checking those same prefixes. L and R
are in the order printed in Pairs or Other lines. The @ sign introduces
two word numbers. Each sequence is truncated at the row count for its side.
See Inside for additional replies on direct lines.
''')
hits=Counter()
for num,m,n,left,right,d,code,*_ in proof.data['Lines']:
    if code=='K' or re.match(r'V[0-9]',code):
        continue
    z=proof.lines[num]
    u,v,a,b,h=z
    out.append(f'Line {num}    ({m},{n})    {left}  {right}    d={d}    {code}')
    for side,letters,state in zip('LR',proof.expand(z,code),(z,(u,v,b,a,h))):
        items=[]
        for i,t in enumerate(letters,1):
            low,high=proof.templates[i,t]
            items.append(f'{i}{t}  {refs(state,low)}  {refs(state,high)}')
        for start in range(0,len(items),3):
            out.append(f'  {side}    '+'      '.join(items[start:start+3]))
    out.append('')
assert hits==proof.children
Path(__file__).with_name('references.txt').write_text('\n'.join(out).rstrip()+'\n')
print(sum(counts.values()),'child uses,',len(strong),'maximal bounds',dict(sources))

# List the reversals separately so all the cases discarded between the
# inverse test and Escape can be checked without rebuilding the index.
def suffix(z,b,u,v):
    if proof.valid(z,b,u,v):
        return '(1)' if u>=proof.start(z,b) else '(6)'
    assert not proof.count(z,b)
    if proof.ck(*proof.state(z,b,u,v)[:4])<=proof.d(z)+proof.d(b):
        return '.'
    assert proof.rangecost(u,v,proof.bit(z)[0]+proof.bit(b)[0])<=proof.d(z)+proof.d(b)
    return 'U'

out=['''TAPE MERGE THROUGH 31/19    /    Reversals in the inverse test

[A], Section 8. Of the 210 rows reaching the inverse test, the 60 below
use the opposite end. The other 150 appear in Escape. Each suffix is read
from the new near end. Its deficit is the sum for its two types. The
order is low, high, then inside where present. A dot means page 10 and U
means Ranges. (1) and (6) refer to the numbered bounds in [A].

Ends   m  n  i    Omitted      Reverse   Suffixes and proofs''']
for (ab,m,n,i),failed in sorted(proof.turned.items(),key=lambda t:(t[1],t[0])):
    a,b=ab
    j=m+1-i
    replies=[]
    for x,y,z,_ in proof.moves[b,j]:
        u,v=m-x,n-y
        replies.append(f'{z}{a}.{u}.{v} {suffix(z,a,u,v)}')
    orig='/'.join(failed)
    out.append(f' {ab}   {m:2} {n:2} {i:2}    {orig:13}{b}{j:<3}      '+'   '.join(replies))
Path(__file__).with_name('reversals.txt').write_text('\n'.join(out)+'\n')
