# Codimension-two sections of the weighted short cap

The original W102 construction notes prove the hyperplane section formula and the pointwise divisibility used below. For a short direction `s`, let `d(s)` count vector planes through it. Translation on the pencil of 91 geometric planes through the affine line of direction `s` shows `d(s) ≡ 1 mod 3`. In particular every short direction lies on a vector plane. The weight `w(s) = (d(s) − 1) / 3` is a nonnegative integer. Its sum over all 112 short directions is 108. If `D` is a projective hyperplane and `h(D)` is the number of the 109 vector hosts contained in it, the existing formula is `w(D) = 24 + 3h(D)`. Here `w(X)` means the sum of the weights of short directions in `X`. [Original W102 proof](https://github.com/tharunekam/math-work/blob/b64214ec2bc8459016e98b38bdd3a4be5cb333ce/research/lefttosolve/mo-460505/w102/constructions/CAP-SECTIONS.md)

Let `W` be a projective flat of codimension two in `PG(6,3)`. It has 121 points. Let `a(W)` count vector hosts whose intersection with the underlying vector space of `W` has vector dimension at least two. Let `b(W)` count hosts contained in `W`. Then

```text
w(W) = a(W) + 3 b(W) − 4.
```

Every vector host meets `W` in vector dimension one, two, or three. Summing the projective intersection sizes over all hosts gives `109 + 3a(W) + 9b(W)`. Counting by points gives `121 + 3w(W)`, since every nonshort point has multiplicity one. Equating the two expressions proves the formula.

There is a second check from the known hyperplane formula. Exactly four hyperplanes contain `W`. A point outside `W` lies in exactly one of them. Their section weights therefore sum to `108 + 3w(W)`. The sum of their four host counts is `a(W) + 3b(W)`, since a host meeting `W` in vector dimension two belongs to exactly one such hyperplane and a contained host belongs to all four. The sum of the four hyperplane formulas gives the same codimension-two identity.

Consequently every completed host family satisfies `a(W) + 3b(W) ≥ 4`. If `W` contains no short directions, it cannot contain any host, since each host has four short directions. Exactly four hosts then meet `W` in projective lines. A search using a partial host selection must account for its unassigned hosts in applying these constraints.
