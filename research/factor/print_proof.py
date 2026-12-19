"""Typeset the finite derivations. Run after XeLaTeX has made extension.pdf and endpoint.pdf."""
import re
from io import BytesIO
from collections import defaultdict
from pathlib import Path

import fitz
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase.pdfmetrics import stringWidth
from reportlab.lib.colors import HexColor
from check import data, holes, inverse, slack, moves, special, order

root = Path(__file__).resolve().parent
buf = BytesIO()
pdf = Canvas(buf, pagesize=(612,792), pageCompression=1)
ink, blue, muted, pale = map(HexColor,['#16212B','#125267','#455C6B','#F0F5F7'])
left,right = 32,580
pages = []
page = 0
def put(x,y,value,size=10,font='Times-Roman',color=ink,center=False):
    text = str(value)
    width = stringWidth(text,font,size)
    if center:
        x -= width/2
    assert x>=24 and x+width<=588,(x,width,text)
    pdf.setFillColor(color)
    pdf.setFont(font,size)
    pdf.drawString(x,y,text)
    return x+width

def rule(y):
    pdf.setStrokeColor(blue)
    pdf.setLineWidth(.55)
    pdf.line(left,y,right,y)

def start(title,desc,span=''):
    global page
    if page:
        pdf.showPage()
    page += 1
    pages.append((title,span,page))
    put(left,750,'TAPE MERGE     /     PART II     /     FINITE DEDUCTIONS',8.5,'Helvetica-Bold',blue)
    put(right-55,750,'13 / 8',9,'Helvetica-Bold',blue,True)
    rule(741)
    put(left,716,title,17,'Times-Bold')
    put(right-stringWidth(span,'Helvetica',10),717,span,10,'Helvetica',muted)
    put(left,698,desc,9.1,'Helvetica',muted)
    rule(49)
    put(left,32,'See Part I, pp. 9–12 for the notation and elementary facts.',8.9,'Times-Italic',muted)
    put(right-24,32,'II  /  '+str(page),9,'Helvetica-Bold',blue,True)

def header(x,y,s,center=False):
    put(x,y,s,8.6,'Helvetica-Bold',blue,center)

def shade(x,y,width,h):
    pdf.setFillColor(pale)
    pdf.rect(x,y,width,h,fill=1,stroke=0)

def replace(s):
    return s.replace('.','·') if s!='-' else '–'

start('Regular and special prefixes','Within each pair, the low reference comes first. A dash leads to the table of special prefixes below.')
for block,(lo,hi) in enumerate([(1,8),(9,15)]):
    y=679-block*188
    header(47,y,'End',True)
    for i in range(lo,hi+1):
        header(95+64*(i-lo),y,i,True)
    for k,(a,*entries) in enumerate(data['Regular']):
        y-=12.47
        if k%2==0:
            shade(left,y-3,548,12.47)
        put(47,y,a,9.9,'Times-Bold',blue,True)
        for i in range(lo,hi+1):
            put(95+64*(i-lo),y,replace(entries[i-1]),9.8,center=True)
put(left,307,'Special',13,'Times-Bold')
put(left+55,307,'A plus joins successive prefixes. The last column is for an inside reply.',9.1,'Helvetica',muted)
for column in range(4):
    x=left+139*column
    for dx,label in zip([12,45,80,114],['Row','Low','High','Inside']):
        header(x+dx,288,label,True)
    for j,(name,*refs) in enumerate(data['Special'][18*column:18*column+18]):
        y=275-12.4*j
        if not j%2:
            shade(x,y-3,130,12.4)
        put(x+12,y,name,9.6,'Times-Bold',blue,True)
        for dx,v in zip([45,80,114],refs):
            put(x+dx,y,replace(v),9.8,center=True)

def groups(items,count):
    for k in range(0,len(items),count):
        yield items[k:k+count]

start('Ranges','A triple gives the largest v at zero, one and two prescribed ends. The column is the deficit d. See page 9.')
header(44,678,'u',True)
for j in range(7):
    header(99+73*j,678,'d = '+str(j),True)
for j,(u,*terms) in enumerate(data['Ranges']):
    y=661-j*13.6
    if j%2==0:shade(left,y-3.5,548,13.6)
    put(44,y,u,10.5,'Times-Bold',blue,True)
    for k,t in enumerate(terms):
        put(99+73*k,y,t.replace('-','–'),10.2,center=True)
put(33,417,'Frontier',14,'Times-Bold')
put(33,399,'Each citation gives the bound at the indicated u, v, number of prescribed ends e, and deficit d.',9.9)
for k,items in enumerate(groups(data['Frontier'],23)):
    x=33+138*k
    for off,label in zip([10,34,58,82,110],['u','v','e','d','Proof']):
        header(x+off,380,label,True)
    for j,fields in enumerate(items):
        y=363-j*13.1
        if j%2==0:shade(x,y-3.5,129,13.1)
        for off,t in zip([10,34,58,82,110],fields):
            put(x+off,y,t,10.4,'Times-Roman'if off!=110 else'Times-Bold',blue if off==110 else ink,True)

start('Short','The unmarked ranges give every entry below the listed upper tail. A dash omits the claim. See Section 9.')
for col,items in enumerate(groups(data['Tail'],45)):
    x=32+111*col
    for off,t in zip([12,35,54,84],['Ends','m','n','Proof']):
        header(x+off,677,t,True)
    for j,fields in enumerate(items):
        y=659-13.3*j
        if not j%2:shade(x,y-3.4,104,13.3)
        for off,t in zip([12,35,54,84],fields):
            put(x+off,y,t.replace('-','–'),9.85,'Times-Bold' if off==12 else 'Times-Roman',blue if off==12 else ink,True)

from check import peaks, candidates, pair as ordered_pair
start('Inverse test','Apply both inequalities in Section 8, then try the opposite end. There are 150 rows left for Escape.')
put(32,668,'Maximal omitted length and slack pairs',13,'Times-Bold')
put(32,649,'At end z keep (u, s) unless another omission has both coordinates at least as large. The other five ends have no omissions.',9.9)
for j,z in enumerate(peaks):
    col,idx=divmod(j,4)
    x,y=32+278*col,625-17*idx
    if not idx%2:shade(x,y-4,270,17)
    put(x+6,y,z,10.3,'Times-Bold',blue)
    put(x+27,y,'    '.join(f'({u}, {s})'for u,s in peaks[z]),10.2)
put(32,535,'Possible moves',13,'Times-Bold')
put(32,516,'Each move must fit under one of the pairs above. L, H and I give the low cut, high cut and inside cut. See Escape for the parents.',9.9)
items=sorted(candidates,key=lambda t:(order.index(t[0]),t[1],t[2],t[3],'LHI'.index(t[4]),t[5]))
for col,block in enumerate(groups(items,28)):
    x=32+185*col
    for off,name in zip([12,47,83,119,153],['z','Gain','Move','X','Min. u']):
        header(x+off,489,name,True)
    for j,(z,delta,a,i,w,X) in enumerate(block):
        y=471-14.9*j
        if not j%2:shade(x,y-4,177,14.9)
        for off,value in zip([12,47,83,119,153],[z,delta,a+str(i)+w,X,max(15,2*i-1)-X]):
            put(x+off,y,value,10.2,'Times-Bold'if off==12 else 'Times-Roman',blue if off==12 else ink,True)

# Each token is kept intact. Numerals in brackets identify the two child proofs.
def format_token(token,size):
    out=[]
    def part(s,scale=1.0,rise=0,bold=False):
        out.append((s,'Times-Bold' if bold else 'Times-Roman',size*scale,rise))
    def cut(s):
        if s=='-':
            part('–')
            return
        if s.startswith('V'):
            part('V ',1,0,True)
            s=s[1:]
        body,ref=s.split('^')
        if body:
            xy,h=body.split('.')
            part(xy)
            part(h,.81,-1.9)
        part('['+replace(ref)+']',.84,2.25)
    if ':' in token:
        i,token=token.split(':')
        part(i.replace('-','–')+': ',1,0,True)
    if '=' in token:
        low,high=token.split('=')
        cut(low)
        part(' = ')
        cut(high)
    elif token.startswith('V'):
        cut(token)
    else:
        prefix,rest=re.fullmatch(r'(\d+\.\d+~?[<>])(.+)',token).groups()
        part(prefix+' ',1,0,True)
        cut(rest)
    return out

def layout(tokens,width,size):
    rows=[]
    row=[]
    length=0
    for token in tokens:
        pieces=format_token(token,size)
        extra=sum(stringWidth(s,f,sz) for s,f,sz,r in pieces)
        assert extra<=width
        if length+extra>width:
            rows.append(row)
            row=[]
            length=0
        row.append(pieces)
        length+=extra+size*.92
    rows.append(row)
    return rows

def show_row(x,y,row,size):
    for pieces in row:
        obj=pdf.beginText(x,y)
        pdf.setFillColor(ink)
        for s,font,sz,rise in pieces:
            obj.setFont(font,sz)
            obj.setRise(rise)
            obj.textOut(s)
            x+=stringWidth(s,font,sz)
        obj.setRise(0)
        pdf.drawText(obj)
        x+=size*.92

def proofs(title,items,names,widths,size):
    positions=[left+3]
    for width in widths:
        positions.append(positions[-1]+width)
    offset=positions[-1]
    arr=[]
    batch=[]
    used=0
    for fields,words in items:
        wrapped=layout(words,right-offset-2,size)
        height=13.2*len(wrapped)+2.4
        if used+height>605:
            arr.append(batch)
            batch=[]
            used=0
        batch.append((fields,wrapped,height))
        used+=height
    if batch:
        arr.append(batch)
    for block in arr:
        start(title,'Brackets cite the prefix and suffix. Each additional answer covers all weaker comparisons by Section 12.' if title=='Inside' else 'Read the low cut, then the high cut. Subscripts give deficits. Brackets cite the prefix and suffix, in order.',
              block[0][0][0]+'  to  '+block[-1][0][0])
        for x,name in zip(positions,names):
            header(x,675,name)
        y=668
        for j,(fields,wrapped,height) in enumerate(block):
            if j%2==0:
                shade(left,y-height,548,height)
            for k,(x,field,width) in enumerate(zip(positions,fields,widths)):
                sz=9.9
                font='Times-Bold' if k==0 else 'Times-Roman'
                sz=min(sz,(width-3)*sz/stringWidth(field,font,sz))
                assert sz>=7.7,(field,sz)
                put(x,y-11.6,field,sz,font,blue if not k else ink)
            for k,words in enumerate(wrapped):
                show_row(offset,y-11.6-k*13.2,words,size)
            y-=height
        assert y>=61

def escape_pages():
    cols=[0,20,34,48,62,113]
    # Keep a whole replacement in one column.
    batches=[]
    part=[]
    h=0
    def key(values):
        name=values[4].split('/')[0]
        z,u,v=name.split('.')
        a,b=ordered_pair(*z)
        return order.index(a),order.index(b),int(u),int(v)
    for idx,values in enumerate(sorted(data['Escape'],key=key),1):
        fields=values[:5]
        words=values[5:]
        wrapped=layout(words,154,9.8)
        height=12.55*max(len(wrapped),len(fields[4].split("/")))+.9
        if h+height>603:
            batches.append(part)
            part=[]
            h=0
        part.append((fields,wrapped,height))
        h+=height
    if part:batches.append(part)
    for no,pair in enumerate(groups(batches,2),1):
        start('Escape','Sorted by omitted suffix up to reversal. Brackets cite prefix and suffix. V proves the state.',
              str(no)+'  /  '+str((len(batches)+1)//2))
        for cn,block in enumerate(pair):
            x=34+278*cn
            for off,label in zip(cols,['ab','m','n','i','Omitted','Replacement']):
                header(x+off,678,label)
            y=666
            for j,(fields,wrap,height) in enumerate(block):
                if j%2==0:shade(x-2,y-height,270,height)
                for k,t in enumerate(fields):
                    if k==4 and '/' in t:
                        for j1,val in enumerate(t.split('/')):
                            put(x+cols[k],y-10.8-j1*12.55,val,9.4)

                    else:
                        size=9.7 if k!=4 else 9.4
                        assert stringWidth(t,'Times-Roman',size)<cols[k+1]-cols[k]
                        put(x+cols[k],y-10.8,t,size,'Times-Bold' if not k else 'Times-Roman',blue if not k else ink)
                for k,row in enumerate(wrap):
                    show_row(x+cols[-1],y-10.8-k*12.55,row,9.8)
                y-=height
escape_pages()
from check import lines, unmarked
from check import prefixes
def showcut(x,y,word,withsource=False):
    if word=='-':
        put(x,y,'–',10.1,center=True)
        return
    body,d=word.split('.')
    source=''
    if withsource and word in prefixes:
        e,r=prefixes[word]
        source='FB'[e]+('·'if r=='.'else r)
    w=stringWidth(body,'Times-Roman',10.5)+stringWidth(d,'Times-Bold',8.7)
    if source:w+=stringWidth(source,'Times-Bold',8.5)+2
    assert w<=62
    x=put(x-w/2,y,body,10.5)
    x=put(x+.3,y-1.9,d,8.7,'Times-Bold')
    if source:put(x+1.7,y+2.2,source,8.5,'Times-Bold',blue)

for j,part in enumerate(groups(data['Patterns'],123),1):
    start('Patterns','Blue superscripts give the strongest outer bit and the prefix proof for Words. A dot means elementary. U means Ranges.',str(j)+'  /  2')
    for col,items in enumerate(groups(part,41)):
        x=32+185*col
        for off,t in zip([9,32,75,141],['i','Key','Low','High']):
            header(x+off,676,t,True)
        for k,(i,tag,lo,hi,num) in enumerate(items):
            y=657-14.65*k
            if not k%2:shade(x,y-4,177,14.65)
            put(x+9,y,i,10.2,'Times-Roman',ink,True)
            put(x+32,y,tag,10.8,'Courier-Bold',blue,True)
            showcut(x+75,y,lo,True)
            showcut(x+141,y,hi,True)

start('Words','Use the first r – 1 letters on the marked side and the first m + 1 – r on the opposite side. Uses count sides.')
for col,items in enumerate(groups(data['Words'],33)):
    x=32+185*col
    for off,t in zip([13,87,158],['No.','Cut sequence','Uses']):
        header(x+off,675,t,True)
    for j,(num,seq,k) in enumerate(items):
        y=655-14.5*j
        if not j%2:shade(x,y-4,177,14.5)
        put(x+13,y,num,10.6,'Times-Bold',blue,True)
        put(x+36,y,seq,10.35,'Courier-Bold')
        put(x+158,y,k,10.3,center=True)
put(32,157,'Example. Line 7 uses word 1 twice.',13,'Times-Bold')
for j,text in enumerate([
    'Its mark is (3, 2) and its lengths are 3 and 5. Read BA on the left and B on the right.',
    'At distance 1, B selects 0/1 and 1*1, both at deficit zero. At distance 2, A selects 1*4 at deficit one and 2*3 at deficit zero.',
    'Both pairs cover all columns. Section 11 gives the residual checks. The same word is used on 206 sides in total.'
]):
    put(32,133-18*j,text,10.55)
# Identify all additional replies in the original orientation.
inside=[([r[0]],r[7:]) for r in data['Lines'] if len(r)>7]
proofs('Inside',inside,['Line','Additional replies in the original orientation'],[36],10.4)

def corner_witness(z):
    m,n,a,b,d=z
    if not a[1]:a,b=b,a
    e,r,s=a
    x=r-1
    for k in range(2):
        for j in (s,s+1):
            y=j+k
            if x<k or y>n:continue
            h=unmarked(x,y,e,k)
            if h+unmarked(m-x,n-j,k,b[0])<=d+k-1:
                return f"{x}{'/*'[k]}{y}.{h}"
    raise AssertionError(z)

def total(row):return int(row[1])+int(row[2])
def head(block):
    return block[0][0]+'–'+block[-1][0]+'     /     m + n = '+str(total(block[0]))+'–'+str(total(block[-1]))

paired=[r for r in data['Lines'] if r[6].startswith('@')]
other=[r for r in data['Lines'] if not r[6].startswith('@')]
for block in groups(paired,192):
    start('Pairs','Left carries the mark. End is the other bit. The final two columns select the words in Section 11.',head(block))
    for col,items in enumerate(groups(block,48)):
        x=32+139*col
        for off,t in zip([12,31,45,65,85,98,110,125],['No.','m','n','Left','End','d','L','R']):
            header(x+off,676,t,True)
        for j,row in enumerate(items):
            num,m,n,a,b,d,key=row
            y=659-12.6*j
            if not j%2:shade(x,y-3,131,12.6)
            for off,t in zip([12,31,45,65,85,98,110,125],[num,m,n,a,b,d,*key[1:].split('/')]):
                put(x+off,y,t,9.55,'Times-Bold'if off in (12,110,125)else'Times-Roman',blue if off in (12,110,125)else ink,True)
for block in groups(other,92):
    start('Other lines','Read each string from its own end. A plus refers to Inside. K gives a cut from the marked end.',head(block))
    for col,items in enumerate(groups(block,46)):
        x=32+278*col
        for off,t in zip([2,27,42,59,93,127,142],['No.','m','n','Left','Right','d','Proof']):
            header(x+off,677,t)
        for j,row in enumerate(items):
            num,m,n,a,b,d,proof,*extra=row
            y=659-13*j
            if not j%2:shade(x,y-3.4,270,13)
            for off,t in zip([2,27,42,59,93,127],row[:6]):
                put(x+off,y,t,9.85,'Times-Bold'if off==2 else 'Times-Roman',blue if off==2 else ink)
            if proof=='K':
                put(x+142,y,'K',9.9,'Times-Bold')
                showcut(x+170,y,corner_witness(lines[num]))
            elif re.match(r'^V[0-9]',proof):
                wrapped=layout([proof],121,9.95)
                assert len(wrapped)==1
                show_row(x+142,y,wrapped[0],9.95)
            else:
                end=put(x+142,y,proof,9.55,'Courier-Bold')
                assert end<=x+258
                if extra:
                    put(x+264,y,'+',10.4,'Helvetica-Bold',blue,True)
pdf.save()

# The extension, its revised endpoint proof, the tables, and the elementary proof.
book=fitz.open(root/'extension.pdf')
assert len(book)==13
toc=[[1,'31/19   /   The extension',1]]+[[2,name,p] for _,name,p in book.get_toc()]
endpoint=fitz.open(root/'endpoint.pdf')
assert len(endpoint)==12
toc.append([1,'[A]   /   Endpoint bounds through 13/8',len(book)+1])
toc.extend([2,name,p+len(book)] for _,name,p in endpoint.get_toc())
book.insert_pdf(endpoint)
base=len(book)
appendix=fitz.open(stream=buf.getvalue(),filetype='pdf')
book.insert_pdf(appendix)
toc.append([1,'[A]   /   Finite deductions',base+1])
prev=''
for title,span,p in pages:
    if title!=prev:
        print(title,base+p)
        toc.append([2,title,base+p])
        prev=title
    if span:
        toc.append([3,span,base+p])
companion=fitz.open(root.parent/'manuscript'/'tape_merge.pdf')
base2=len(book)
book.insert_pdf(companion)
toc.append([1,'Companion   /   The 8/5 bound',base2+1])
toc.extend([2,name,base2+p] for _,name,p in companion.get_toc() if p>0)
book.set_toc(toc)
book.set_page_labels([{'startpage':0,'style':'D','firstpagenum':1},
                      {'startpage':13,'prefix':'A-','style':'D','firstpagenum':1},
                      {'startpage':base,'prefix':'II-','style':'D','firstpagenum':1},
                      {'startpage':base2,'prefix':'C-','style':'D','firstpagenum':1}])
book.save(root/'tape_merge_paired.pdf',deflate=True,garbage=4,use_objstms=1)
print(len(book),'pages including',len(appendix),'pages of deductions')
