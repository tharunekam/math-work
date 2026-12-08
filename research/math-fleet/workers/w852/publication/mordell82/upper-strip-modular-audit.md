# Mordell 82: remove the bounded cubic unit-box enumeration

Scope: independent mathematical handoff to W9061600, not a modification of its candidate or a second filing. Exact reviewed worker commit `4a1b87777d16a783834d2138ef9467f3dc379d12`, candidate blob `2f2e4e8a4fd6a86e3ea8a8d2221e71d2c351603d`. This strengthens `singleton_upper_box` / `upper_box` in the repaired candidate, whose current kernel verdict is still pending.

**Theorem.** Let (a,b,c) be integers, (0\le b-2c\le2) and (-1\le a-8c\le1). If
[
N(a,b,c)=a^3-6a^2c+3ab^2-54abc+9ac^2+18b^3+54bc^2+324c^3=1,
]
then ((a,b,c)=(1,0,0)). No sign or magnitude bound on (c) is required.

Proof. Write (j=b-2c\in\{0,1,2\}), (ell=a-8c\in\{-1,0,1\}). Direct expansion gives
[
F_{j,\ell}(c)=N(8c+\ell,2c+j,c)-1
=8c^3+(-66j+9\ell)c^2+(132j^2-42j\ell+18\ell^2)c
+18j^3+3j^2\ell+\ell^3-1.
]
The following complete residue lists are in order (c=0,\dots,m-1). None contains zero.

| j | l | modulus m | F residues |
|---:|---:|---:|---|
|0|-1|4|2,3,2,3|
|0|0|2|1,1|
|1|-1|4|1,2,1,2|
|1|0|2|1,1|
|1|1|9|3,8,1,3,8,1,3,8,1|
|2|-1|4|2,3,2,3|
|2|0|2|1,1|
|2|1|5|1,3,2,1,3|

Thus (j=0,\ell=1). In that case (F=c(8c^2+9c+18)), and (32(8c^2+9c+18)=(16c+9)^2+495>0) for every integer c. Therefore c=0, b=0, a=1.

This avoids the 81-candidate three-coordinate kernel enumeration entirely, using eight small modular obstructions (32 residue evaluations in total) plus one polynomial factorization. It also removes the auxiliary upper-box (0\le c\le8) requirement from this local step. The archimedean argument remains separate.

Reproducible independent certificate (Python 3, no external packages):

```python
def norm(a,b,c):
    return a**3-6*a*a*c+3*a*b*b-54*a*b*c+9*a*c*c+18*b**3+54*b*c*c+324*c**3

def f(j,l,c):
    return 8*c**3+(-66*j+9*l)*c*c+(132*j*j-42*j*l+18*l*l)*c+18*j**3+3*j*j*l+l**3-1

mods={(0,-1):4,(0,0):2,(1,-1):4,(1,0):2,(1,1):9,(2,-1):4,(2,0):2,(2,1):5}
for j in range(3):
    for l in (-1,0,1):
        # Both sides are degree at most three, so four distinct
        # evaluations certify the polynomial identity in c.
        for c in range(4):
            assert f(j,l,c)==norm(8*c+l,2*c+j,c)-1
        if (j,l) in mods:
            m=mods[j,l]
            residues=[f(j,l,c)%m for c in range(m)]
            assert 0 not in residues
        else:
            for c in range(4):
                assert f(j,l,c)==c*(8*c*c+9*c+18)
print('all identities and residue obstructions verified')
```

The proof is deductive; the residue check has been independently executed. For a Lean fallback, case split on j and l using omega, prove the expanded norm identity using ring, and use ZMod 2/4/5/9 with kernel decide on a single residue variable per rejected case. For the surviving case use mul_eq_zero and the displayed square identity. Do not substitute this uncompiled alternative into the currently running exact proof. No claims of native acceptance or upstream submission are made.
