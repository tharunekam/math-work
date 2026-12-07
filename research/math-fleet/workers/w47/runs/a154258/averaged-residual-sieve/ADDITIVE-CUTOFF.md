# Composite survivors at additive distance from the square-root cutoff

Use the [distinct eligible shifts](../consecutive-shifts/prefix-maximum/PROOF.md) S and A(y)=#(S∩[0,y]). Write A(y)=0 for y<2, B=4/(9(log φ)²), and A(y)=B(log y)²+O(log y) as y→∞. For ε(n)≥0 count the distinct odd composite residuals r=n−h≥3 with h∈S whose least prime factor p satisfies p≥√n−ε(n). Let I(X) count all such pairs (n,r) through X and N(X) the number of distinct inputs having at least one such residual.

## 1. An exact cutoff with only squares

For 0≤ε(n)≤1 every surviving composite is an odd prime square. At most one occurs at any n. Write r=pq with p≤q both odd. If q≠p then q≥p+2, and hence n≥p(p+2)+2=(p+1)²+1. That contradicts √n≤p+1. Distinct candidate odd primes cannot both lie in [√n−1,√n). Conversely p² is a survivor exactly when n=p²+h with h∈S and √n−p≤ε(n).

For constant 0<d≤1 the exact count is

    I(X)=N(X)=Σ_{p odd prime, p²≤X} A(min(X−p², 2dp+d²)).

In particular d=1 includes h=2p+1. The [registered floor cutoff](../analysis/prime-square-sieve/SIEVE-REDUCTION.md) excludes that endpoint. For every fixed d in this range, I(X)∼(B/2)√X log X, by the prime number theorem. The fact that d drops out follows from log(2dp+d²)∼log p. At d=0 there are no survivors, since h≥2.

## 2. The transition inside a unit interval

Fix λ>0 and take ε(n)=λ n^(−β). For 0<β<1/2,

    N(X)=I(X)+O(1) ∼ (B/2)(1−2β)² √X log X.

All sufficiently large survivors are squares. In their shell n=p²+O(p), so the exact condition h≤λ n^(−β)(√n+p) bounds the largest permissible h between (2λ−η)p^(1−2β) and (2λ+η)p^(1−2β) for any fixed 0<η<2λ and all sufficiently large p. The lower inclusion follows by substituting n=p²+h into the same inequality throughout the smaller range. Thus the number in a complete shell is asymptotic to B(1−2β)²(log p)². For the prime sum one may first restrict to τ√X≤p≤(1−τ)√X; the omitted ranges cost O(τ√X log X) for fixed 0<τ<1/2. Let τ decrease to zero. Overlaps are possible only among finitely many initial inputs.

At β=1/2 put Kλ=#{h∈S : h<2λ}. Then

    I(X)=Kλ π(√X)+Oλ(1),    N(X)=I(X)+Oλ(1).

For n≥λ, squaring p√n≥n−λ gives exactly n(2λ−h)≥λ². The strict threshold h<2λ is essential. Every one of the finitely many eligible h below it eventually works for every odd prime p. Each fixed h alters the upper prime count π(√X) by Oλ(1). Above the critical exponent (β>1/2), only finitely many inputs survive, since λ n^(−β)(√n+p)→0. In particular ε(n)=1/√n admits no survivors at any n≥5: there is no eligible shift below 2.

## 3. Widening by less than the typical prime spacing

Suppose d₀≤ε(n)=o(log n) for all sufficiently large n, with d₀>0. Both counts satisfy

    I(X) ∼ N(X) ∼ (B/2)√X log X.

Almost every exceptional input, as a proportion of these exceptional inputs themselves, has exactly one surviving composite and it is a prime square. This includes any fixed d>1. The statement concerns composite survivors. The existence of a prime witness for every input is a separate open assertion.

Let D=max(1,max_{5≤n≤X} ε(n)), so D=o(log X). Small least factors p≤max(D,5) account for O((1+D)² log²(3+D)) incidences because n≤(p+D)². Otherwise write r=pq. The bound q≤p+2D+D²/p≤p+3D< p² forces q to be prime: every factor of q is at least p. If q>p, the possible gaps k=q−p are even and 0<k≤3D. The standard two-dimensional upper-bound sieve gives, uniformly in k,

    #{p≤Y : p, p+k prime} ≪ Y/(log Y)² ∏_{ℓ|k, ℓ>2 prime} (1+1/(ℓ−2)).

The mean of the displayed product over positive k≤H is bounded uniformly: expand over odd squarefree divisors m of k, and sum ⌊H/m⌋ against ∏_{ℓ|m}1/(ℓ−2). The resulting Euler product ∏_{ℓ>2}(1+1/(ℓ(ℓ−2))) converges. With Y=√X there are O(D√X/(log X)²) such prime pairs. At most A(X)=O((log X)²) shifts occur per pair, so all nonsquare survivors together contribute O(D√X)=o(√X log X).

For square incidences bound the variable width below by d₀ and above by D. Away from p within a fixed proportion of either endpoint 0,√X we have log(2Dp+D²)=(1+o(1))log p uniformly, and both comparison counts have the same leading term by the prime number theorem and the shift count. Endpoint estimates as in §2 give the formula for I. Two different square survivors at the same n require two primes within D, and each pair gives at most A(X) shared inputs. The same gap estimate bounds all such pairs of simultaneous square incidences by O(D√X). Discarding each nonsquare incidence and all multiple-square inputs therefore does not affect the leading term for N or the uniqueness assertion.

H. Siebert, *Montgomery’s weighted sieve for dimension two*, Monatsh. Math. 82 (1976), 327–336, supplies the prime-pair bound; its unspecified absolute constant is all that is needed. See also [O. Ramaré, The Mathematics of Explicit Methods, Chapter 16](https://ramare-olivier.github.io/TME-EMT/Latex/booklet.pdf). Sections 1 and 2 use only the elementary factor gap, the shift count, and the prime number theorem.
