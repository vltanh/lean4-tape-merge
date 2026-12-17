"""Append the five tables to an already compiled ten-page article."""
from io import BytesIO
from pathlib import Path
import sys
from textwrap import wrap

import fitz
from reportlab.lib.colors import HexColor
from reportlab.pdfgen.canvas import Canvas

here = Path(__file__).resolve().parent
book = fitz.open(sys.argv[1])
assert len(book)==10
toc = [[1,"Theorem and proof outline",1]]
for i,title in enumerate(["The adversary","Cuts and costs","Induction","Length reductions",
                          "Interior rows","Seven inequalities","18 boundary rows","Reading the tables","Finite lengths"],2):
    toc.append([2,title,i])
headers = {
    "Families": "Family      Weight      Corrected length / upper endpoint",
    "Replies": "ID       Near     Row     Low cut           High cut          Single answer",
    "Rows": "Family      Reply IDs for rows 1 through 18, in order",
    "Exceptions": "Family   Row    m     n     V or R followed by the moves",
    "Auxiliary": "m     n     Left     Right     d     V or R followed by the moves",
}
widths = {"Families":[11,12],
          "Replies":[9,9,8,18,18],"Rows":[11]+[4]*18,
          "Exceptions":[9,7,6,6],"Auxiliary":[6,6,9,10,6]}
sections = {}
for line in (here/"ledger.txt").read_text().splitlines():
    if line.startswith("["):
        key = line[1:-1]
        sections[key] = []
    else:
        sections[key].append(line.split())

def layout(key,parts):
    prefix = "".join(t.ljust(w) for w,t in zip(widths[key],parts))
    suffix = " ".join(parts[len(widths[key]):])
    for line in wrap((prefix+suffix).rstrip(),width=96,subsequent_indent=" "*9,
                     break_long_words=False,break_on_hyphens=False):
        assert len(line)<=96
        yield line

def page_key(k,parts):
    if k=="Auxiliary":
        return " x ".join(parts[:2])
    if k=="Exceptions":
        return parts[0]+" / "+parts[1]
    return parts[0]

buf = BytesIO()
pdf = Canvas(buf,pagesize=(612,792),pageCompression=1)
ink,teal,muted,shade = map(HexColor,["#132C40","#006C69","#476373","#ECF5F3"])
all_lines = []
def draw(x,y,font,size,string,color=ink,right=False):
    pdf.setFont(font,size)
    pdf.setFillColor(color)
    (pdf.drawRightString if right else pdf.drawString)(x,y,string)
def show(key,group):
    number = len(book)+len(all_lines)+1
    draw(45,753,"Helvetica-Bold",9,"TAPE MERGE    /    CASE TABLES",teal)
    draw(566,753,"Helvetica",9,"Proof sections 3 - 8     |     31/19",muted,True)
    pdf.setStrokeColor(muted)
    pdf.line(45,744,566,744)
    draw(45,720,"Helvetica-Bold",16,key)
    draw(566,720,"Helvetica",10,page_key(key,group[0][1])+"   to   "+page_key(key,group[-1][1]),muted,True)
    draw(47,699,"Courier-Bold",8.8,headers[key],teal)
    row,words = 0,[]
    for i,t,lines in group:
        words+=t
        if i%2==0:
            pdf.setFillColor(shade)
            pdf.rect(45,691-10.4*(row+len(lines)),521,10.4*len(lines),stroke=0,fill=1)
        for s in lines:
            draw(47,683-row*10.4,"Courier",8.8,s)
            row+=1
    assert row<=61
    draw(45,35,"Helvetica",9,"Table entries %d - %d  of  %d"%(group[0][0]+1,group[-1][0]+1,len(sections[key])),muted)
    draw(566,35,"Helvetica-Bold",10,str(number),teal,True)
    pdf.showPage()
    all_lines.append(words)

for key,records in sections.items():
    first = len(book)+len(all_lines)+1
    toc.append([1,key,first])
    group,count,divide = [],0,None
    for i,t in enumerate(records):
        lines = list(layout(key,t))
        if count+len(lines)>61:
            show(key,group)
            group,count = [],0
        if key in ("Auxiliary","Exceptions"):
            tag = "m = "+t[0] if key=="Auxiliary" else t[0]
            if tag!=divide:
                toc.append([2,tag,len(book)+len(all_lines)+1])
                divide = tag
        group.append((i,t,lines))
        count+=len(lines)
    if group:
        show(key,group)
    print(key,first,"through",len(book)+len(all_lines))
pdf.save()
tables = fitz.open(stream=buf.getvalue(),filetype="pdf")
book.insert_pdf(tables)
book.set_toc(toc)
book.save(here/"proof.pdf",garbage=4,deflate=True)
with fitz.open(here/"proof.pdf") as doc:
    for i,expected in enumerate(all_lines,10):
        printed = doc[i].get_text(clip=fitz.Rect(40,101,575,740)).split()
        assert printed==expected, (i+1,printed[:12],expected[:12])
    print("Matched every table token on",len(all_lines),"pages.")
