"""Run with python3 verify_binary.py binary-packets.json."""
import json, sys
from math import gcd

def check(p):
    n, g, h = p["dimension"], p["g"], p["h"]
    assert n == 2*g*h
    q, order = 1 << (g*h), (1 << n)-1
    mod = int(p["modulus_hex"],16)
    assert mod.bit_length() == n+1 and mod & 1
    def mul(x,y):
        z=0
        while y:
            if y&1: z ^= x
            x <<= 1
            if x>>n: x ^= mod
            y >>= 1
        return z
    def power(x,e):
        z=1
        while e:
            if e&1: z=mul(z,x)
            x=mul(x,x)
            e >>= 1
        return z
    def pgcd(x,y):
        while y:
            while x.bit_length() >= y.bit_length(): x ^= y << (x.bit_length()-y.bit_length())
            x,y=y,x
        return x
    z=2
    for j in range(1,n+1):
        z=mul(z,z)
        if j<=n//2: assert pgcd(z^2,mod)==1
    assert z==2
    base=int(p["expected_base"])
    if p["family"]=="inverse":
        assert base == -(1<<(g*p["j"]))%(q-1)
    else:
        assert p["family"]=="Bracken-Leander" and (n//2)%4==0
        assert base == ((1+2**(n//8)+2**(n//4))<<p["rotation"])%(q-1)
    assert len(p["rows"])==2
    d,di=[int(row["exponent"]) for row in p["rows"]]
    assert d*di%order==1 and gcd(d,order)==1
    size=p["fibre_size"]
    assert size>=6 and size%2==0
    for row,b in zip(p["rows"],(base,pow(base,-1,q-1))):
        e=int(row["exponent"])
        assert 0<e<order and e%(q+1)==1 and e%(q-1)==b
        output=int(row["output_hex"],16)
        xs={int(x,16) for x in row["inputs_hex"]}
        assert len(xs)==len(row["inputs_hex"])==size
        assert xs=={x^1 for x in xs} and 0<output<=order
        assert all(0<=x<=order and power(x,e)^power(x^1,e)==output for x in xs)
    return size*2

if __name__=="__main__":
    packets=[p for name in sys.argv[1:] for p in json.load(open(name))]
    assert packets
    print("Verified",2*len(packets),"exponents and",sum(check(p) for p in packets),"original derivative values")
