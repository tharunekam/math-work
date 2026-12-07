"""Independently select and verify concrete witnesses for the registered finite step."""
import hashlib
import json
from pathlib import Path
from math import isqrt

ROOT = Path(__file__).resolve().parent
BOUND = 1_000_000
EXCEPTIONS = [2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285]
SAME_Z = [3, 5, 480]
def elements(mask):
    out = []
    while mask:
        low = mask & -mask
        out.append(low.bit_length() - 1)
        mask -= low
    return out
def totients(m):
    phi = list(range(m+1))
    for p in range(2, m+1):
        if phi[p] == p:
            for k in range(p, m+1, p):
                phi[k] -= phi[k]//p
    return phi
def scan(base, zs, mask):
    one = two = 0
    for z in zs:
        hit = (base << (z*(z+1)//2)) & mask
        two |= one & hit
        one |= hit
    return one, two
def bitmask(nums):
    return sum(1 << i for i in set(nums))
def main():
    mask = (1 << (BOUND+1)) - 1
    maxz = (isqrt(8*BOUND+1)-1)//2
    phi = totients(2200)
    expected1, expected2 = mask ^ 3, mask ^ bitmask([0, 1, *SAME_Z, *EXCEPTIONS])
    xs = list(range(isqrt(isqrt(BOUND))+1))
    bx = bitmask(x**4 for x in xs)
    ys = [i for i in range(1,len(phi)) if i*phi[i]<=BOUND]
    base = 0
    for i in ys:
        base |= bx << (i*phi[i])
    one, two = scan(base,range(1,maxz+1),mask)
    assert (one&expected1, two&expected2) == (expected1,expected2), (elements(expected1&~one)[:80],elements(expected2&~two)[:80])
    full = {'max_y_tested':len(phi)-1,'max_z':maxz,'full_ys':len(ys),'x_count':len(xs),'zero':elements(mask&~one),'fewer_than_two_distinct_z':elements(mask&~two)}
    # Keep small values initially. Supplement only the scarce witnesses still needed.
    chosen = set(y for y in ys if y<=360)
    core_b = 0
    for y in chosen: core_b |= bx << (y*phi[y])
    one, two = scan(core_b,range(1,maxz+1),mask);rare0=elements(expected1&~one);rare1=elements(expected2&~two)
    ts={z*(z+1)//2:z for z in range(1,maxz+1)};xpow=[x**4 for x in xs]
    for v in sorted(set(rare0+rare1)):
        goal = 2 if v in rare1 else 1
        zs = set()
        for y in sorted(chosen):
            for xp in xpow:
                z=ts.get(v-y*phi[y]-xp)
                if z is not None:zs.add(z)
        if len(zs)>=goal:continue
        for y in ys:
            if y in chosen:continue
            usable={z for xp in xpow if (z:=ts.get(v-y*phi[y]-xp))is not None}
            if usable-zs:chosen.add(y);zs.update(usable)
            if len(zs)>=goal:break
        assert len(zs)>=goal,v
    base=0
    rows=[[y,y*phi[y]] for y in sorted(chosen)]
    for y,cy in rows:base |= bx<<cy
    one,two=scan(base,range(1,maxz+1),mask)
    assert (one&expected1,two&expected2)==(expected1,expected2)
    full.update({'source':'exact finite nonnegative integer OR/AND, totient by Euler sieve','needed_three_same_z':SAME_Z,'initial_y_limit':360,'initial_missing1':len(rare0),'initial_missing2':len(rare1),'selected_rows':rows,'ys':len(rows),'reified_bitmap_bits':base.bit_length(),'reified_bitmap_sha256':hashlib.sha256(base.to_bytes((base.bit_length()+7)//8,'little')).hexdigest()})
    (ROOT/'coverage.json').write_text(json.dumps(full,indent=2)+'\n')
    print({k:v for k,v in full.items() if k!='selected_rows'},flush=True)
if __name__=='__main__':main()
