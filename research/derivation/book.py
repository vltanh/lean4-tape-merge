"""Write the numerical derivations from the exact choices, checking all links."""
from deduce import *
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from textwrap import wrap

here=Path(__file__).resolve().parent
def nm(a):
    return code.get(a, "FB"[a[0]]+str(a[1])+"."+str(a[2]))
def tag(a,b,d):
    return code[a]+code[b]+str(d)
def value(st):
    m,n,a,b,d=st
    return m+n-1-marked(a)-marked(b)-d
def show(st):
    m,n,a,b,d=st
    return f"{m} {n} {nm(a)} {nm(b)} {d}"
def labels(st):
    return nm(st[2])+','+nm(st[3])
def order(st):
    return st[0]+st[1],-marked(st[2])-marked(st[3]),st[4]
def ample(u,v):
    return u[:2]==v[:2] and value(u)>=value(v) and stronger(u[2],v[2]) and stronger(u[3],v[3])
auxids={}
proofs={}
for m,n,l,r,d,typ,*moves in data['Auxiliary']:
    st=int(m),int(n),label(l),label(r),int(d)
    assert st not in proofs
    proofs[st]=typ,moves
for idx,st in enumerate(sorted(proofs,key=order),1):
    auxids[st]='A%04d'%idx
excids={(st,i):'E%04d'%j for j,(st,i) in enumerate(exceptions,1)}
@cache
def reason(st):
    m,n,a,b,d=st
    assert supported(*st)
    if not min(m,n):
        return 'Z',0
    if not (a[1] or b[1]) and d>=0 and (n==m+1 or n==m and a[0]+b[0]<=1):
        return 'Alt',m+n-1
    choices=[]
    for l,r,h in W:
        new=m,n,l,r,h
        if ample(new,st) and member(*new):
            choices.append((int((a,b)!=(l,r)),tag(l,r,h),value(new)))
    if choices:
        _,s,v=min(choices)
        return s,v
    for l,r,h,_,_ in aux[m,n]:
        new=m,n,l,r,h
        for inv in [False,True]:
            cur=reverse(new) if inv else new
            if ample(cur,st):
                choices.append((int((a,b)!=cur[2:4]),('~' if inv else '')+auxids[new],value(new)))
    _,s,v=min(choices)
    return s,v

def subt(st,t,typ,i=0,j=0):
    m,n,a,b,d=st
    s=step(st,t,typ,i,j)
    if not t:
        return [s]
    x,y,c,h=parse(t)
    if typ=='<':
        l,r=a,(c,x+1-i,y+1-j)
    elif typ=='>':
        l,r=(a[0],i,j),bit(c)
    else:
        l=split(a,x,y,c)[0]
        r=split(b,m-x,n-y+c,c)[1]
    return [(x,y,l,r,h),s]

def evidence(st,t,typ,i=0,j=0):
    kids=subt(st,t,typ,i,j)
    out=[]
    total=int(typ!='V')
    scores=[]
    for child in kids:
        assert order(child)<order(st)
        name,v=reason(child)
        assert v>=value(child)
        total+=v
        out.append(name)
        scores.append(str(v))
    assert total>=value(st)
    return '+'.join(out),'+' .join(scores+(['1'] if typ!='V' else []))+'='+str(total)

def concrete(st,typ,moves,only=0):
    m,n,a,b,d=st
    if typ=='V':
        t=moves[0]
        ref,v=evidence(st,t,'V')
        return ['V  '+t+'   '+ref+'   '+v]
    cuts=[]
    cells={}
    for t in moves:
        if '<' in t or '>' in t:
            rev,i,j,sgn,part=re.fullmatch(r'(~?)(\d+)\.(\d+)([<>])(.*)',t).groups()
            i,j=int(i),int(j)
            if rev:
                ref,v=evidence(reverse(st),part,sgn,m+1-i,n+1-j)
            else:
                ref,v=evidence(st,part,sgn,i,j)
            cells[i,j]=(t,ref,v)
        else:
            x,y,c,h=parse(t)
            cuts.append((x,y,c,t,*evidence(st,t,'R')))
    out=[]
    for i in ([only] if only else range(1,1+((m+1)//2 if a==b else m))):
        l=a[2] if a[1] and i>=a[1] else 0
        r=n-b[2] if b[1] and m+1-i>=b[1] else n
        if l>=r:
            out.append(f"{i:2}   public cells cover the row")
            continue
        low=max([z for z in cuts if z[0]<i and z[1]-z[2]>l],key=lambda z:z[1]-z[2],default=None)
        high=min([z for z in cuts if z[0]>=i and z[1]<r],key=lambda z:z[1],default=None)
        def showcut(z):
            return f"{z[3]:<9}{z[4]:<14}{z[5]}" if z else '-'
        end=l if not low else low[1]-low[2]
        start=r+1 if not high else high[1]+1
        out.append(f"{i:2}   {end:2}   {showcut(low):<35}   {start:2}   {showcut(high)}")
        for j in range(end+1,start):
            t,ref,v=cells[i,j]
            out.append(f"          {t:<21} {ref:<14} {v}")
    return out

def actinfo(st,i,act):
    tok,how,j=act
    part,sep,after=decompose(tok)
    kids=subt(st,part,how,i,j)
    names=[reason(z)[0] for z in kids[:-1]]
    if sep:
        mid=reverse(kids[-1]) if sep=='~' else kids[-1]
        sub=subt(mid,after,'V')
        names.append(reason(sub[0])[0])
    return '+'.join(names) or 'keep'

def familyrow(name,i):
    a,b,d=key(name)
    num,(m0,M,D,H,G,summ,hot,bad)=claims[name,i]
    tags=[]
    # Dimensions at this point are only used to determine the fixed pieces.
    for res,act in zip(summ,recipe(i,a,recipes[num][2]),strict=True):
        X,Y,l,u,f,gap=res
        names=actinfo((37,55,a,b,d),i,act)
        tags.append(f"{names}>{X},{Y},{tag(l,u,f)},{gap}")
    marks=','.join(map(str,hot)) or '-'
    out=[f"{i:2} {num:3}  {m0:2} {M:2} {D:2} {H:2} {G:2}    "+"   ".join(tags)]
    if hot or bad:
        groups=defaultdict(list)
        for m,n in bad:
            groups[m].append((n,excids[(m,n,a,b,d),i]))
        items=[]
        for m,points in groups.items():
            n1,e1=points[0]
            nt,et=points[-1]
            if n1==nt:
                items.append(f"{m},{n1}/{e1}")
            elif nt-n1+1==len(points) and int(et[1:])-int(e1[1:])==nt-n1:
                items.append(f"{m},{n1}-{nt}/{e1}-{et}")
            else:
                items.extend(f"{m},{n}/{e}" for n,e in points)
        out+=wrap("      C "+marks+"     E "+('   '.join(items) or '-'),width=100,
                  subsequent_indent=" "*10,break_on_hyphens=False,break_long_words=False)
    return out

if __name__=='__main__':
    rows=[line for name,i in claims for line in familyrow(name,i)]
    print(len(rows),max(map(len,rows)),max(rows,key=len))
    lines=[s for st,(typ,mov) in proofs.items() for s in concrete(st,typ,mov)]
    print(len(lines),max(map(len,lines)),max(lines,key=len))
    lines=[s for (st,i),(typ,mov) in exceptions.items() for s in concrete(st,typ,mov,i)]
    print(len(lines),max(map(len,lines)),max(lines,key=len))
