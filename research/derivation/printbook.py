"""Typeset the explicit finite deductions. Requires Python 3.10+ and ReportLab."""
from book import *

ink,teal,slate,pale,shade=map(HexColor,['#132C40','#006C69','#476373','#E6F3F0','#F4F7F9'])
width,height=680,868
c=Canvas(str(here/'cases.pdf'),pagesize=(width,height),pageCompression=1,invariant=1)
c.setTitle('Tape merge through 31/19 | Finite deductions')
c.setAuthor('Tape merge research notes')
left=34
row=11.8
page=0
top=0
last=''
mark=0
def put(x,y,t,font='Helvetica',size=10,col=ink):
    assert x+c.stringWidth(t,font,size)<=width-left+1,(t,font,size)
    c.setFont(font,size)
    c.setFillColor(col)
    c.drawString(x,y,t)
def strip(h,color):
    c.setFillColor(color)
    c.rect(left-4,top-(h-1)*row-3,width-2*left+8,h*row,stroke=0,fill=1)
def new(section='',label='',legend=''):
    global top,page,last
    if page:c.showPage()
    page+=1
    code='p%d'%page
    c.bookmarkPage(code)
    if last!=section:
        c.bookmarkPage(code+'section')
        c.addOutlineEntry(section,code+'section',level=0,closed=True)
        last=section
    if label:c.addOutlineEntry(label,code,level=1)
    put(left,height-33,'TAPE MERGE    /    FINITE DEDUCTIONS','Helvetica-Bold',10,teal)
    put(width-120,height-33,'31 / 19     |    II','Helvetica-Bold',10,slate)
    put(left,height-59,section,'Helvetica-Bold',19)
    if label:put(345,height-58,label,'Helvetica-Bold',13,teal)
    put(left,height-80,legend,'Helvetica',10.2,slate)
    c.setStrokeColor(teal)
    c.line(left,height-89,width-left,height-89)
    c.setStrokeColor(slate)
    c.line(left,39,width-left,39)
    put(left,22,'Comparison lower bound   /   See Part I for definitions and proof rules','Helvetica',9,slate)
    put(width-left-24,22,str(page),'Helvetica-Bold',10,teal)
    top=height-106
def can(n):return top-row*(n-1)>=50
def line(t,bold=False,col=ink):
    global top
    assert can(1)
    put(left,top,t,'Courier-Bold' if bold else 'Courier',10,col)
    top-=row
def block(lines,first=False):
    global mark
    assert can(len(lines))
    if first:
        strip(1,pale)
        line(lines[0],True,teal)
        lines=lines[1:]
    elif mark%2:strip(len(lines),shade)
    for t in lines:line(t)
    mark+=1

new('Guide to the deductions','','Use the printed index on the last page of Part I to find any numbered deduction in Part II.')
def guide(heading,body):
    global top
    put(left,top-7,heading,'Helvetica-Bold',13,teal)
    top-=27
    for s in body.splitlines():
        for t in wrap(s,width=106,break_on_hyphens=False):
            put(left,top,t,'Helvetica',11)
            top-=15
    top-=10
guide('1   Replies   /   408 rules',"""Read the low and high cuts from left to right. A dash omits an operation. The last column gives any answer at the single gap. The suffix of a cut is the budget of the first piece. A star means sharing. A plus or tilde within a rule gives a second, voluntary cut from the near or far end of the remaining piece.""")
guide('2   Rows   /   126 oriented families, 18 positions each',"""Use the section for the ordered family and take the reply number at i. The columns m0, M, D, H and G(H) give the size bounds of Part I. Each action lists its fixed pieces in order, then > followed by X,Y, the remaining family and the nonnegative slack. The word keep means that no fixed piece was split off. An omitted action has no column.
C lists candidate first lengths where a corrected upper bound might bind. E gives every actual exception as m,n and a reference. A range pairs consecutive second lengths with consecutive references. If there is no continuation both lists are empty.""")
guide('3   Exceptional rows   /   E0001 through E1247',"""A heading gives m n a b d, the query row i, and the required score. V is a voluntary split proving the whole state. Otherwise use the two blocks on the next line. A block contains a column limit, a cut, its child references and the score calculation. The first covers j at most its limit. The second covers j at least its limit. A dash uses only the public cells on that side, possibly none. Indented answers settle any gap.""")
guide('4   Auxiliary states   /   A0001 through A3105',"""These give all query rows, omitting reflected rows for equal labels. A tilde before a reference reverses the child. Before a cell i.j it reverses the state and the indicated coordinates before applying the sign. Read each family reference at the child lengths and use Part I for its weight and corrections. Z is a pure word. Alt is alternation.
A V proof fits on one line. Other lines include +1 for the current comparison. The score may exceed the target because a child was strengthened. Use the simultaneous induction order in Part I for every reference, including references to a family.""")
guide('Example   /   A0006',"""Here m=1, n=4, both ends require B and the budget is 1. For j at most 2 use 0.2.1. The two pieces score 0 and 2. For j at least 3 use 1.2.0. The two pieces score 2 and 0. Counting the query, both answers give 3 as required.""")
assert top>=39,top
print('Replies',page+1)
for j in range(0,len(data['Replies']),112):
    part=data['Replies'][j:j+112]
    size=(len(part)+1)//2
    new('1    Replies','Rules %s to %s'%(part[0][0],part[-1][0]),'Each rule has the near label and row followed by the low cut, high cut and single answer.')
    def rep(r):
        q,a,i,lo,hi,si=r
        return f'{q:>3}  {a} {i:>2}  {lo:<14} {hi:<14} {si}'
    legend=' No  a  i  low            high           gap'
    block([f'{legend:<52}'+legend],True)
    for pos,z in enumerate(part[:size]):
        t=rep(part[pos+size]) if pos+size<len(part) else ''
        block([f'{rep(z):<52}'+t])
print('Rows',page+1)
for z in range(0,len(data['Rows']),2):
    part=data['Rows'][z:z+2]
    def rowpage(name):new('2    Rows',name,'Each action shows the fixed references > X,Y,remaining family,slack. C lists candidates. E lists exact exceptions.')
    rowpage('    /    '.join(x[0] for x in part))
    for name,*ids in part:
        def header():block([f'{name:<6}i  No   m0  M  D  H  G     Actions in reply order'],True)
        if not can(5):rowpage(name)
        header()
        for i in range(1,19):
            ls=familyrow(name,i)
            if not can(len(ls)):
                rowpage(name+'   continued')
                header()
            block(['     '+s if len(s)<=96 else ' '+s for s in ls])
        top-=row*.6
def chunks(seq):
    chunk=[]
    n=0
    for item in seq:
        if n+len(item[1])>60:
            yield chunk
            n=0
            chunk=[]
        chunk.append(item)
        n+=len(item[1])
    if chunk:yield chunk
def proofsheets(section,seq):
    print(section,page+1)
    for part in chunks(seq):
        new(section,part[0][0]+'  to  '+part[-1][0],'State      m n a b d     |     V gives a voluntary cut. Other lines show i, the low block (j <= end) and the high block (j >= start).')
        for id,ls in part:
            block(ls,len(ls)>1)
def entry(st,id,t,moves,i=0):
    intro=f"{id}   {show(st):<18} "+(f"i {i:2}   " if i else "")+f"target {value(st):2}"
    ls=concrete(st,t,moves,i)
    return id,([intro+'    '+ls[0]] if t=='V' else [intro]+ls)
proofsheets('3    Exceptional rows',(entry(st,excids[st,i],t,mv,i) for (st,i),(t,mv) in exceptions.items()))
proofsheets('4    Auxiliary states',(entry(st,id,*proofs[st]) for st,id in auxids.items()))
c.save()
print('Pages',page)
