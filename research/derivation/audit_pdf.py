"""Check rendered data and re-add the comparison counts directly from the PDFs."""
from book import *
import fitz

part1=fitz.open(here/'proof.pdf')
part2=fitz.open(here/'cases.pdf')
assert (len(part1),len(part2))==(22,357)
def clean(t):
    return ''.join(t.split()).replace('\u2212','-')
def words(t):
    return ' '.join(t.split())
def rendered(p):
    return part2[p-1].get_text().splitlines()[7:]

full=clean(''.join(p.get_text() for p in part1))
tex=(here/'proof.tex').read_text()
for block in re.findall(r'\\begin{verbatim}(.*?)\\end{verbatim}',tex,re.S):
    for line in block.strip().splitlines():
        assert clean(line) in full, line
for cells in data['Families']:
    assert ''.join(cells) in full
for row in (here/'moves.txt').read_text().splitlines():
    assert clean(row) in full
for (name,cost),lst in diff.items():
    assert cost+'['+str(max(z[0] for z in lst))+','+str(min(z[1] for z in lst))+']' in full
for seq in data['Replies']:
    p=(int(seq[0])-1)//112+2
    assert words(' '.join(seq)) in words(' '.join(rendered(p))),seq
for index,(name,*nums) in enumerate(data['Rows']):
    ps=rendered(6+index//2)
    start=next(j for j,z in enumerate(ps) if z.startswith(name+' '))
    expected=[words(s) for i in range(1,19) for s in familyrow(name,i)]
    assert expected==[words(s) for s in ps[start+1:start+1+len(expected)]],name

cases={}
target=None
count=0
for p in range(69,358):
    lines=rendered(p)
    assert lines[0].split()[0]+'/'+str(p) in full
    for s in lines:
        if re.match('[EA][0-9]{4} ',s):
            key,mm,nn,aa,bb,dd,*tail=s.split()
            assert key not in cases
            st=int(mm),int(nn),label(aa),label(bb),int(dd)
            i=int(tail[1]) if key.startswith('E') else 0
            target=int(tail[tail.index('target')+1])
            assert target==int(mm)+int(nn)-1-int(dd)-int(label(aa)[1]>0)-int(label(bb)[1]>0)
            cases[key]=(st,i,[])
            if ' V ' in s:
                cases[key][2].append(words('V '+s.split(' V ',1)[1]))
        else:
            cases[key][2].append(words(s))
        for left,right in re.findall(r'(\d+(?:\+\d+)*)=(\d+)',s):
            assert sum(map(int,left.split('+')))==int(right)>=target
            count+=1
assert len(cases)==len(proofs)+len(exceptions)
for key,(st,i,ls) in cases.items():
    if i:
        assert excids[st,i]==key
        typ,mov=exceptions[st,i]
    else:
        assert auxids[st]==key
        typ,mov=proofs[st]
    assert ls==[words(s) for s in concrete(st,typ,mov,i)],key
print('All rendered tables and',len(cases),'deductions matched, with',count,'score sums re-added.')
