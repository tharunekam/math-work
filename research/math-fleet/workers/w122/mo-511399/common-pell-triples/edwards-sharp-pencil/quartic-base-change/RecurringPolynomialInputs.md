# Fixed polynomial proposals on infinitely many integer specializations

Consider the quartic pencil c(w)=w⁴+6w²+12 and target y²=(1+3x)(1+4x)(1+c(w)x). Among *all* f in Q[w] of degree at most two, the only proposal x=f(w) giving a positive integer solution at infinitely many odd w coprime to three is f=(w²−1)/12. No fixed polynomial of any odd degree can do so. This includes attempts that impose extra Pell conditions on w.

Write F=(1+3f)(1+4f)(1+cf). If its squarefree part in Q[w] has degree at least three, the smooth hyperelliptic curve obtained by dividing out its square factor has positive genus. Clearing a fixed rational denominator makes a square integral at each qualifying integer w, apart from the finitely many zeros of the divided factor. Siegel’s integral-point theorem therefore gives only finitely many such w. [Siegel’s theorem, §1.2](https://link.springer.com/article/10.1007/s00209-022-03030-7)

The first two factors of F are coprime. A factor shared by 1+3f and 1+cf must divide c−3=(w²+3)². A factor shared by 1+4f and 1+cf must divide c−4=(w²+2)(w²+4). All three possible irreducibles have degree two. For odd deg f, removing their powers from each of 1+3f and 1+4f leaves odd degree, so each supplies a different unshared irreducible of odd multiplicity. The squarefree part has degree at least two and has the same odd parity as 3 deg f+4. Thus its degree is at least three.

For positive constant f, 1+c(w)f is a separable quartic: the critical points have w=0 or w²=−3, at which its value is 1+12f or 1+3f. This case is finite too.

For a quadratic f with a nonzero linear coefficient, neither 1+3f nor 1+4f can contain any of the listed even quadratics. All three factors are therefore coprime. At most one of the first two has a repeated root, by their discriminants. If neither does, there are already four simple roots. Otherwise the remaining irreducible factors of odd multiplicity must all come from the other quadratic in order for the squarefree degree to be at most two. Thus 1+cf must be a square up to a scalar. Write f=A[(w+p)²−k] with p≠0. Comparing coefficients would make the monic square root of (1+cf)/A equal to w³+p w²+(3−k/2)w+p(3+k/2). Its linear coefficient after squaring forces k²=−12, impossible over Q.

It remains to take f=ks+l in s=w², k≠0, with c=s²+6s+12. F has degree five in s. If its squarefree part in s has degree at least three, at least two nonzero simple roots remain and their pullbacks produce at least four simple roots in w. Thus the squarefree part in s must have degree one. When 1+cf is squarefree, both distinct linear roots of 1+3f,1+4f must occur among its roots. This gives f=(s−1)/12 or f=−(s+7)/12. When the cubic 1+cf has a repeated root, its sole odd-multiplicity root must match one of the two linear roots. Hence the line passes through one of (−3,−1/3),(−2,−1/4),(−4,−1/4).

| Point on the line | Cubic discriminant |
|---|---|
| (−3,−1/3) | −k²(108k²−1) |
| (−2,−1/4) | −(8k−1)³(24k+1)/64 |
| (−4,−1/4) | −(8k+1)³(24k−1)/64 |

The rational slopes yield f=−(s+8)/24, s/8, −(s+6)/8, or (s−2)/24. The two positive proposals give no integer when w is odd. The remaining positive f=(w²−1)/12 is the known polynomial section. These arguments rule out infinitely recurring third-input proposals of odd degree or degree at most two on this fixed chart. Individual higher-rank specializations can still have extra inputs, as w=13 illustrates.
