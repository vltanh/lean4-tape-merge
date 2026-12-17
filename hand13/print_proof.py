"""Typeset the finite derivations. Run after XeLaTeX has made proof.pdf."""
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
    put(left,750,'TAPE MERGE     /     PART II     /     EXPLICIT DEDUCTIONS',8.5,'Helvetica-Bold',blue)
    put(right-55,750,'13 / 8',9,'Helvetica-Bold',blue,True)
    rule(741)
    put(left,716,title,17,'Times-Bold')
    put(right-stringWidth(span,'Helvetica',10),717,span,10,'Helvetica',muted)
    put(left,698,desc,9.1,'Helvetica',muted)
    rule(49)
    put(left,32,'See Part I, pp. 9-10 for the notation and elementary facts.',8.9,'Times-Italic',muted)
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

for block in groups(data['Short'],88):
    start('Short','The second length starts at n and increases by one. A repeat count includes the first occurrence.',
          block[0][0]+'  to  '+block[-1][0])
    for col,items in enumerate(groups(block,44)):
        x=left+277*col
        for dx,s in zip([4,29,48,72],['Ends','m','n','Reasons']):
            header(x+dx,675,s)
        for j,(ab,m,n,*tokens) in enumerate(items):
            y=658-13.83*j
            if j%2==0:
                shade(x,y-3.4,271,13.83)
            put(x+4,y,ab,10.3,'Times-Bold',blue)
            put(x+29,y,m,10.2)
            put(x+48,y,n,10.2)
            stop=put(x+72,y,'  '.join(tokens).replace('-','–'),9.8)
            assert stop<=x+269,(tokens,stop-x)

# Optional reading aid for Section 8. The omissible gains stop at 11.
gain=defaultdict(list)
for (a,i),entries in moves.items():
    for j,(x,y,z,delta) in enumerate(entries):
        if delta<=11:
            gain[z,delta].append(a+str(i)+'LHI'[j]+'.'+str(x))
assert max(slack(*ab,u,v) for ab,u,v in holes)==11
def fold(tokens,width,size):
    row=[]
    for token in tokens:
        if stringWidth('   '.join(row+[token]),'Times-Roman',size)>width:
            assert row
            yield row
            row=[]
        row.append(token)
    yield row

def tabulate(items,names,cols,offset,title,description):
    blocks=[]
    batch=[]
    height=0
    for fields,tokens in items:
        rows=list(fold(tokens or ['–'],right-offset-4,10.1))
        h=12.3*len(rows)+1.65
        if height+h>602:
            blocks.append(batch)
            batch=[]
            height=0
        height+=h
        batch.append((fields,rows,h))
    if batch:
        blocks.append(batch)
    for no,block in enumerate(blocks,1):
        start(title,description,str(no)+'  /  '+str(len(blocks)))
        for x,name in zip(cols+[offset],names):
            header(x,675,name)
        y=668
        for j,(fields,lines,h) in enumerate(block):
            if not j%2:
                shade(left,y-h,548,h)
            for k,(x,field) in enumerate(zip(cols,fields)):
                put(x,y-10.7,field,10.3,'Times-Bold' if k==0 else 'Times-Roman',blue if k==0 else ink)
            for k,line in enumerate(lines):
                put(offset,y-10.7-k*12.3,'   '.join(line),10.1)
            y-=h

tabulate([((z,delta),gain[z,delta]) for z in order for delta in range(12) if (z,delta) in gain],
         ['z','Gain','End, row, side and X'],[37,60],95,'Gains',
         'For gains up to 11, F10I.11 means the inside cut at F10 removes 11 A keys. L and H denote low and high.')
tabulate([((ab,u,v,slack(*ab,u,v)),inverse[ab,u,v]) for ab,u,v in holes],
         ['Ends','u','v','Slack','Surviving choices and replacement numbers'],[36,65,85,104],143,'Index',
         'Each line is one omission. BT1.1 means near suffix B, parent end T, row 1, replacement 1. A dash means no use.')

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
        height=13.5*len(wrapped)+3
        if used+height>605:
            arr.append(batch)
            batch=[]
            used=0
        batch.append((fields,wrapped,height))
        used+=height
    if batch:
        arr.append(batch)
    for block in arr:
        start(title,'Read the low cut, then the high cut. Subscripts give deficits. Brackets cite the prefix and suffix, in order.',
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
                show_row(offset,y-11.6-k*13.5,words,size)
            y-=height
        assert y>=61

proofs('Escape',[([str(i)]+t[:5],t[5:]) for i,t in enumerate(data['Escape'],1)],
       ['No.','Ends','m','n','i','Omitted suffix','Replacement'],
       [24,26,17,17,16,97],10.2)
proofs('Lines',[(t[:6],t[6:]) for t in data['Lines']],
       ['No.','m','n','Left','Right','d','Row and deductions'],[29,18,18,33,33,14],10.5)
pdf.save()

# Keep the companion's original pagination. Outline ranges locate any citation.
book=fitz.open(root/'proof.pdf')
assert len(book)==11
toc=[[1,'Part I   /   The induction',1]]+[[2,name,p] for _,name,p in book.get_toc()]
base=len(book)
appendix=fitz.open(stream=buf.getvalue(),filetype='pdf')
book.insert_pdf(appendix)
toc.append([1,'Part II   /   Explicit deductions',base+1])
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
                      {'startpage':base,'prefix':'II-','style':'D','firstpagenum':1},
                      {'startpage':base2,'prefix':'A-','style':'D','firstpagenum':1}])
book.save(root/'tape_merge_13_8.pdf',deflate=True,garbage=4,use_objstms=1)
print(len(book),'pages including',len(appendix),'pages of deductions')
