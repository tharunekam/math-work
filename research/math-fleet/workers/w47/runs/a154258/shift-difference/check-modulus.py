import json

fib=[0,1]
for _ in range(2,31):
    fib.append(fib[-1]+fib[-2])
entries=[(s,t,fib[s]+fib[t]**2) for s in range(2,31) for t in range(2,16) if fib[s]%2 or fib[t]%2]
values={z for _,_,z in entries}
for modulus in range(1,1204142):
    residues={z%modulus for z in values}
    if all((r+98)%modulus not in residues for r in residues):
        break
assert (len(entries),len(values),modulus,len(residues))==(356,337,2584,126)
mask=sum(1 << r for r in residues)
assert all((mask >> (z%modulus))&1 and not (mask >> ((z+98)%modulus))&1 for z in values)
period=[]
a,b=0,1
while not period or (a,b)!=(0,1):
    period.append(a)
    a,b=b,(a+b)%modulus
full={(u+v*v)%modulus for u in period for v in period if u%2 or v%2}
hits=sorted(r for r in full if (r+98)%modulus in full)
assert len(period)==36 and len(full)==151 and len(hits)==8
print(json.dumps(dict(rectangle_entries=len(entries),distinct_shifts=len(values),
    least_separating_modulus=modulus,rectangle_residues=len(residues),decimal_mask=str(mask),
    full_period=len(period),full_residues=len(full),full_plus98_preimages=hits)))
