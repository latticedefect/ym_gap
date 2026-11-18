import sys,re,json
L=[l.rstrip().split("\x0c")[-1] for l in open(sys.argv[1])]
anc=[i for i,l in enumerate(L) if l.startswith("0apggsscc")]
assert len(anc)==256
hdr=[]
for r,n in enumerate(anc):
    h=None
    for j in range(n-1,max(n-45,-1),-1):
        if re.match(r"^%d( |$)"%(r+1),L[j]): h=j;break
    hdr.append(h)
print("headers found",sum(h is not None for h in hdr),file=sys.stderr)
def e8parse(tok):
    out=[];t=0
    while t<len(tok):
        x=tok[t]
        if x=="-": out.append(-int(tok[t+1])/int(tok[t+2]));t+=3
        elif x=="1" and t+1<len(tok) and tok[t+1]=="2": out.append(0.5);t+=2
        else: out.append(float(x));t+=1
    return out
rows=[]
for r in range(256):
    h=hdr[r]; n=anc[r]; end=hdr[r+1] if r<255 else len(L)
    head="\n".join(L[h:n]); data="\n".join(L[n:end])
    m=re.search(r"(?:^|\s)9([A-Za-z0-9].*)",head,re.S)
    groups=re.sub(r"=\s*$","",m.group(1).replace("\n"," ").strip()) if m else ""
    groups=[g.strip() for g in re.split(r",\s*",re.sub(r"^.*?\s9(?=[A-Z0-9])","",groups)) if g.strip()]
    bits=L[n+1].strip()
    def grab(tag):
        m=re.search(r"\n"+tag+r"(\s|$)",data)
        if not m: return None
        s=m.start(); e=data.find("<",s); return data[s+len(tag)+1:e].split()
    bn=grab("Bn8"); e8=grab("E88"); rt=grab("Rt8"); wt=grab("Wt8")
    ht=re.search(r"\nHt (\d+)",data)
    el=re.search(r"\nHt \d+\n(\S+)\n(\d+)",data)
    fpi=re.findall(r"Triad fpi=(\d+)",data)
    sm=re.findall(r"fp_sm=(\d+)\D+([0-9A-F]+)H",data)
    inval="Invalid octonion" in data
    rows.append(dict(seq=r+1,sym=re.sub(r"^%d"%(r+1),"",L[h]).strip(),groups=groups,bits=bits,bn="".join(bn or []),
       e8=e8parse(e8) if e8 else None,rt=rt,wt=wt,ht=int(ht.group(1)) if ht else None,
       el=list(el.groups()) if el else None,fpi=fpi,sm=sm,invalid=inval))
json.dump(rows,open(sys.argv[2],"w"),ensure_ascii=False)
