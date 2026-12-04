"""Construct sparse six-input certificates only for eight outstanding d at n=12."""
import collections,itertools,json,pathlib
P=8191; Q=4096; MASK=4095; ds=[59,89,97,209,307,341,461,479]
def km(a,b):
    z=0
    while b:
        if b&1:z^=a
        b>>=1;a<<=1
        if a&Q:a^=P
    return z
def pw(x,e):
    z=1
    while e:
        if e&1:z=km(z,x)
        e>>=1;x=km(x,x)
    return z
def wide(a,b):
    z=0
    while b:
        p=b&-b
        z^=a<<(p.bit_length()-1)
        b-=p
    while z.bit_length()>12:
        z^=P<<(z.bit_length()-13)
    return z
def pow2(x,e):
    v=1
    for c in bin(e)[2:]:
        v=wide(v,v)
        if c=="1":v=wide(v,x)
    return v
def cost(x):
    return min(x.bit_count(),13-x.bit_count())
def fp(b):
    return [n for n in (1,2,3,4,6,12) if pw(b,2**n)==b]
def pows(d,z):
    bits=bin(d)[3:]; v=z; out=[]
    for b in bits:
        w=km(v,v);out.append([v,v,w]);v=w
        if b=="1":w=km(v,z);out.append([v,z,w]);v=w
    assert v==pw(z,d)
    return out,v
res=[]
for d in ds:
    F=collections.defaultdict(list)
    for x in range(0,Q,2):
        b=pw(x,d)^pw(x^1,d)
        F[b].append(x)
    def costpair(x):return cost(x)+cost(x^1)
    opts=[]
    for b,xs in F.items():
        if len(xs)<3:continue
        xv=sorted(xs,key=lambda x:(costpair(x),x))[:3]
        opts.append((sum(map(costpair,xv)),len(fp(b))==1,max(map(costpair,xv)),cost(b),b,xv))
    _,_,_,_,b,xs=min(opts)
    vals=[z for x in xs for z in (x,x^1)]
    assert len(set(vals))==6
    computed=[pow2(z,d) for z in vals]
    assert all(v^w==b for v,w in zip(computed[::2],computed[1::2]))
    pairs=[pows(d,z) for z in vals]
    inv=[[x,y,pw(x^y,4094)] for i,x in enumerate(vals) for y in vals[:i]]
    assert all(wide(x^y,iv)==1 for x,y,iv in inv)
    res.append({"d":d,"b":b,"base_pairs":xs,"six":vals,"powers":computed,"output_fixed_degrees":fp(b),"xor_difference_inverses":inv,"chains":[p[0] for p in pairs]})
out={"schema":"a401119-n12-eight-candidate-witness-input-v1","phi13_poly":P,"scope":"Eight selected negative classes only, not a census or a kernel result.","rows":res}
pathlib.Path("n12-phi13-witnesses.json").write_text(json.dumps(out,separators=(",",":"))+"\n")
for r in res:print(r["d"],r["b"],r["base_pairs"],r["output_fixed_degrees"])
