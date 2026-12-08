# An elementary obstruction for large even quotient degree

Let `q ≥ 4096` be even. Write `H=q²+q+1`, `M=4p`, and `λ=M−H`. Use the exterior bound `2s≤5q` proved for even `q≥72`. The column Cauchy bound gives `sλ≥4M`, so `λ>q+4` since `8(q²+q+1)>5q(q+4)`. The centered exterior-incidence Gram has quadratic form at most `(q+4)‖x‖²`. Every observable constant across shared exterior endpoints has Gram eigenvalue λ, as each core edge's two endpoint weights sum to λ. Centering this observable shows it is constant. Thus the pair graph of the exterior is connected on its edges. Its positive vertex weights are one pair `0<a<b`, with `a+b=λ`, and the class sizes `A,B` satisfy `aA=bB=M`. These steps have standalone native Lean proofs through `exterior_pair_divisors`.

Every core vertex has exactly one exterior neighbor in each positive weight class. For the class indicator h of a weight t, we have Bh=1, so (CB+BE)h=J h gives B(Eh)=(#class−q−1)1. On the exterior pair graph each edge therefore has a constant sum of its two values Eh. Its low endpoint's value is an edge observable constant across either endpoint, hence constant globally. Consequently the two classes have equitable neighbor counts α,β from a low vertex and γ,δ from a high vertex, ordered as low, high. They obey

```
A=q+1+α+γ,      B=q+1+β+δ,      aγ=bβ.
```

The last equality follows from Aβ=Bγ by counting the cross edges and multiplying by ab/M. Exterior vertices of weight zero do not enter these counts. Counting nonreturning two-walks between distinct low vertices, using only intermediate positive vertices, gives `α(α−1)+β(γ−1)≤A−1`.

The constants below deliberately allow slack. The principal quadratic bound is `(q+1)λ≤2M`, hence `(q−1)λ≤2H`, giving `λ≤2q+4` since `q≥8`. Each positive weight has `(q+1)b≤M`, so `b≤q+2`. Also `A+B≤s≤5q/2` and `B≥q+1`, so `A≤3q/2` and `a=M/A>2q/3`. In particular `b≤2a`.

Put `S=α+γ=A−q−1`. From the low wedge,
`α(α−1)≤3q/2` and `γ(γ−1)≤2β(γ−1)≤3q`.
It follows that `S≤2+3√q`, using `√(3/2)<5/4` and `√3<7/4`. In particular `S≤q/16` for `q≥4096`.
Since `M≥q²`, and `a(q+S+1)=M`, we also have `q−a≤S+1`. The sharper statement `q−a≤S` follows from `M>q(q+1)`: if `a<q−S`, then `a(q+1+S)≤(q−S)(q+1+S)≤q(q+1)`. Thus `a≥15q/16`. It follows that `b/a≤11/10`. The identity `aγ=bβ` and the wedge now give

```
S² ≤ 2(α²+γ²) ≤ (11/5)(α²+βγ)
   ≤ (11/5)(A−1+α+β) ≤ (11/5)(q+2S) ≤ 5q/2 .
```

For the number-theoretic step put `x=q−a`, `y=q−b` as signed integers. The bound on b gives `y≥−2`; moreover `y<x≤S`. Since
`M=q²+3q+1−x−y`, divisibility by a and b gives integers

```
u=((x+1)²−y)/a,      v=((y+1)²−x)/b,
A=q+x+3+u,             B=q+y+3+v .
```

If y=−2, the numerator of v is 1−x and its absolute value is smaller than b=q+2; hence x=1. Now a=q−1 divides M=(q+1)(q+2), and hence divides 6, impossible. If y=−1 then b=q+1 divides x, and −1<x<q forces x=0. Then a=q divides M=(q+1)(q+2) and hence divides 2. We may therefore assume `0≤y<x`. Thus `u≥1` because its numerator is positive. We have `x+1≤S` since S=x+2+u. Also `v≤2` since `(y+1)²−x≤(x+1)²≤5q/2<3b`.

If β>0, then `aγ=bβ` implies `a divides (x−y)β`, a strictly positive integer. Indeed b−a=x−y. By β≤B−q−1=y+2+v and v≤2 this gives

```
4a ≤ 4(x−y)(y+4) ≤ (x+4)² ≤ (S+2)²
   ≤ 5q/2+4S+4 ≤ 11q/4+4 < 15q/4 ≤ 4a,
```

a contradiction. Thus β=γ=0. The low wedge gives S(S−1)≤q+S. Since `S=x+2+u≥x+3`, it follows `q≥S²−2S≥x²+4x+3`. But u≥1 gives `a=q−x≤(x+1)²−y`, hence `q≤x²+3x+1−y`, also impossible.

This route uses no conjugate-eigenvalue or rank constraints. The finite `q<4096` verification needs its own treatment of the complementary `λ≤q+4` range. These statements apply only to the specified two-exterior family.
