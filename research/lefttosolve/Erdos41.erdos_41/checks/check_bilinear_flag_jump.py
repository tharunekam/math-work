"""Finite-field regressions for the bilinear jump and the cubic zero count."""
from itertools import combinations_with_replacement, product
from pathlib import Path
import json
import random


class Field:
    """Polynomial coordinate arithmetic modulo X^d - t, for the test fields."""
    def __init__(self, p, d, t):
        self.p, self.d, self.t = p, d, t
        self.vectors = [self.coords(i) for i in range(p**d)]
        self.size = p**d
        self.plus = [[self.encode(a+b for a,b in zip(x,y))
                      for y in self.vectors] for x in self.vectors]
        self.times = [[self.mul(x,y) for y in self.vectors] for x in self.vectors]
        assert all(0 not in row[1:] for row in self.times[1:])

    def coords(self, z):
        return tuple((z//self.p**j) % self.p for j in range(self.d))

    def encode(self, cs):
        return sum((c % self.p)*self.p**j for j,c in enumerate(cs))

    def mul(self, a, b):
        c = [0]*self.d
        for i,x in enumerate(a):
            for j,y in enumerate(b):
                k = i+j
                c[k%self.d] += x*y*(self.t if k>=self.d else 1)
        return self.encode(c)

    def power(self, x, n):
        y = 1
        while n:
            if n % 2:
                y = self.times[y][x]
            x = self.times[x][x]
            n //= 2
        return y


def rank(rows, p):
    basis = {}
    for row in rows:
        row = list(row)
        for j in sorted(basis):
            coeff = row[j]
            row = [(a-coeff*b) % p for a,b in zip(row,basis[j])]
        pivot = next((i for i,x in enumerate(row) if x), None)
        if pivot is not None:
            basis[pivot] = [x*pow(row[pivot],-1,p) % p for x in row]
    return len(basis)


def check_flags(f, op, trials, rng):
    assert all(op(x,y) for x in range(1,f.size) for y in range(1,f.size))
    checked = 0
    sample = []
    for _ in range(trials):
        basis = []
        while len(basis)<f.d:
            x = rng.randrange(1,f.size)
            if rank([f.vectors[y] for y in basis+[x]],f.p)>len(basis):
                basis.append(x)
        w = [0]
        for j in range(1,f.d+1):
            w.append(rank([f.vectors[op(x,y)] for x,y in product(basis[:j],repeat=2)], f.p))
        assert all(w[i]>=i for i in range(f.d+1))
        for i in range(1,f.d+1):
            for j in range(i+1,f.d+1):
                if j>w[i]:
                    assert (j-i)*(w[j]-w[i])>=i
                    assert (j-i)*(w[j]-j+1)>=i
                    assert (w[i]-i+1)*(w[j]-w[i])>=i
                    checked += 1
        sample.append(w)
    return dict(flag_count=trials, nonvacuous_jumps=checked,
                dimension_profiles=sorted(set(map(tuple,sample))))


def check_curve(f):
    q, add, mult = f.size, f.plus, f.times
    squares = [mult[x][x] for x in range(q)]
    cubes = [mult[x][squares[x]] for x in range(q)]
    total = 0
    signed_zeros = 0
    seen = set()
    for x,y,z in combinations_with_replacement(range(q),3):
        key = (add[add[x][y]][z], add[add[squares[x]][squares[y]]][squares[z]],
               add[add[cubes[x]][cubes[y]]][cubes[z]])
        assert key not in seen
        seen.add(key)
        total += 1
    for x,y in product(range(q),repeat=2):
        z=add[x][y]
        eq = add[cubes[x]][cubes[y]]==cubes[z]
        assert eq == (min(x,y,z)==0)
        signed_zeros += eq
    assert signed_zeros==3*q-2
    return dict(B3_sorted_triples=total, cubic_schur_zeros=signed_zeros)


def main():
    rng = random.Random(570439)
    results = []
    for p,d,t,lam in [(5,2,2,2),(7,2,3,2),(7,3,2,3)]:
        f = Field(p,d,t)
        mul, add = f.times, f.plus
        fp = [f.power(x,p) for x in range(f.size)]
        fpp = [fp[z] for z in fp]
        assert f.power(lam,(f.size-1)//(p-1))!=1
        negative_lam=(-lam)%p
        def twisted(x,y):
            return add[mul[x][y]][mul[negative_lam][mul[fp[x]][fpp[y]]]]
        bilinear = {'field':check_flags(f,lambda x,y:mul[x][y],75,rng),
                    'twisted':check_flags(f,twisted,75,rng)}
        if d%2:
            def symmetric(x,y):
                return add[mul[fp[x]][y]][mul[x][fp[y]]]
            bilinear['symmetric_twist'] = check_flags(f,symmetric,75,rng)
        row=dict(prime=p,degree=d,modulus_constant=t,flags=bilinear)
        if f.size<=49:
            row['graph']=check_curve(f)
        results.append(row)
    output=Path(__file__).with_name('bilinear-flag-jump-checks.json')
    output.write_text(json.dumps(dict(seed=570439,cases=results),indent=2)+'\n')
    print(output)


if __name__=='__main__':
    main()
