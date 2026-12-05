"""Read W93 table expressions as encoded. Adapted from the W126 W93 replay audit."""
import re

def decode(source,name,n):
    rows=[]
    for m in re.finditer(r'(?m)^def '+name+r'([0-9]+) : Array Nat := #\[(.*)\]$',source):
        if int(m[1])*64!=len(rows):raise ValueError('incorrect table length')
        rows.extend(int(x,0) for x in m[2].split(','))
    if len(rows)!=n:raise ValueError(f'{name}: {len(rows)} versus {n}')
    tab=lambda v:[int(x,0) for x in re.search(r'(?m)^def '+name+v+r' : Array Nat := #\[(.*)\]$',source)[1].split(',')]
    xs,ys=tab('A'),tab('B');g=256
    formula=re.search(r'def '+name+r'Decode.*?if x % 2 = 0 then \(\(p >>> \((\d+) \* \(\(x >>> 1\) % (\d+)\)\)\) % (\d+)\).*?if x % 4 = 1 then \(\(q >>> \(\d+ \* \(\(x >>> 2\) % (\d+)\)',source,re.S)
    if not formula:raise ValueError('unknown proof table expression')
    w,z,cap,y=map(int,formula.groups()); assert cap==1<<w
    out=[]
    for j,v in enumerate(rows):
        a=xs[j//g];c=ys[j//g];row=[]
        while v>1:
            if not v&1:s=(a>>(w*((v>>1)%z)))%cap;v>>=z.bit_length()
            elif v%4==1:s=(c>>(w*((v>>2)%y)))%cap;v>>=1+y.bit_length()
            else:s=(v>>2)%cap;v>>=w+2
            row.append(s)
        if v!=1:raise ValueError('invalid table terminator')
        out.append(row)
    return out

