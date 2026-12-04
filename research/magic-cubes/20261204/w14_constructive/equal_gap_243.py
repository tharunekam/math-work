"""Check the complete 3-adic unit-denominator case of the doubled rectangle."""
mod=243
cubes={pow(i,3,mod) for i in range(mod)}
values=set()
for a in cubes:
    for b in cubes:
        for c in cubes:
            if c%3==0 or (a-b-7*c)%mod:continue
            t=a*b*pow(c,-2,mod)%mod
            values.add((t,(t*t-7*t+343)%mod))
assert values=={(8,108),(170,108)} and 108 not in cubes
print("complete unit-denominator pairs mod 243",sorted(values))
