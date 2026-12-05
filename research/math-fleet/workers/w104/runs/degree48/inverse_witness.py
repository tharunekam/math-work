"""Transfer the norm collision to its inverse and check both powers directly."""
import csv
from pathlib import Path

folder=Path(__file__).resolve().parent
q=2**24;mask=q-1;order=q*q-1;modulus=q|0x1b;eta=2097152

def mul(x,y):
    value=0
    while y:
        if y&1:value^=x
        y>>=1;x<<=1
        if x&q:x^=modulus
    return value

def product(x,y):
    a,b=x&mask,x//q;c,d=y&mask,y//q
    bd=mul(b,d)
    return (mul(a,c)^mul(eta,bd))|((mul(a,d)^mul(b,c)^bd)*q)

def power(x,d):
    value=1
    while d:
        if d&1:value=product(value,x)
        x=product(x,x);d>>=1
    return value

with (folder/'final.csv').open() as source:
    [row]=csv.DictReader(source)
roots=[int(row[f'x{j}']) for j in range(3)];b=int(row['output']);d=int(row['d'])
assert all(power(x,d)^power(x^1,d)==b for x in roots)
inv=pow(d,-1,order);h=q+1;other=2**16
shift=next(j for j in range(48) if (inv*(1<<j)%order)%(q-1)==q-2 and (inv*(1<<j)%order)%h==other)
e=(inv*(1<<shift))%order
newroots=sorted(product(power(x,d),power(b,order-1))&~1 for x in roots)
assert len(set(newroots))==3
out=power(newroots[0],e)^power(newroots[0]^1,e)
assert all(power(x,e)^power(x^1,e)==out for x in newroots)
newrow=dict(row,s=q-2,r=other,d=e,output=out,norm_matches=0,**{f'x{j}':x for j,x in enumerate(newroots)})
with (folder/'final-both.csv').open('w') as target:
    writer=csv.DictWriter(target,fieldnames=list(row),lineterminator='\n');writer.writeheader();writer.writerows([row,newrow])
print(f'inverse exponent rotation {shift}; independent scalar checks passed for both nonreal certificates')
