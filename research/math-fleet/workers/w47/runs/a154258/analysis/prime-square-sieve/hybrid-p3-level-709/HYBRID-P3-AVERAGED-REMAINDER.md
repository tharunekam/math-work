# Hybrid Richert improvements and an averaged, one-sided distribution target for P3

2026-12-08, independent W47 lane. Written deduction from the previous analytic P4 proofs, **not** a Lean-checked theorem, **not** a registered solution. The inherited Gallagher transfer, joint upper sieve and normalized moment lemmas have not been independently peer-reviewed. The P3 conclusions here are conditional; the root and unrestricted H1/H2 remain open.

## 1. Main claims, retaining the original domain

Use the exact original eligible supplied pair i,j>=2, u=F_i+F_j^2<=X^epsilon, and the competing deep rectangle and fixed prime-root progression of FIXED-PROGRESSION-P4.md (495d1eb69a7fd1d22e555d27e59646f4e58deb51). For each fixed q and unit class a0 modulo q, the constants epsilon,c>0 are uniform in u, and at least c of the proportion of prime roots X<m<=2X in that progression have a competing eligible v with (m-1)^2<r=m^2+u-v<m^2, r odd and squarefree, globally nonaxis displacement and private prime factors. The prior geometric restrictions on indices, arbitrary fixed progression, and fixed finite forbidden displacement menus are retained.

The following three conclusions follow from the same written sieve and moment inputs with new exact scalar certificates:

* Ordinary Bombieri-Vinogradov: Omega(r)<=4 and P^-(r)>X^.104 (previous cutoff .103).
* Conditional on EH(.709): Omega(r)<=3 and P^-(r)>X^.137. The previous sufficient full distribution level was .726; this version trades some cutoff size for a weaker distribution level.
* Conditional on EH(.719): Omega(r)<=3 and P^-(r)>X^.17. This strictly weakens the previous .726 distribution assumption **without** decreasing the .17 roughness cutoff.

EH(theta) has exactly the prime-count maximum-residue meaning stated in CONDITIONAL-P3.md (605d1c225ed09f9e2ebf032042ffbbcd710f5838). It is not established at either new level. Section 4 gives a substantially more specialized sufficient averaged one-sided remainder assertion, requiring neither a general prime-distribution theorem nor individual uniform-in-displacement asymptotics.

## 2. Mixed upper subtraction on a fixed partition

Retain the proof of FOUR-FACTOR.md (621d3be5fb9183a909bf2419a153962599466dfd), including its nonexceptional large-prime dimension-one model transfer and integer dimension-two Selberg denominator. Use the deep rectangle/exceptional squareclass deletion and progression normalization in FIXED-PROGRESSION-P4.md. In particular the protected primes dividing the fixed q are omitted from both products, and their missing Euler factors cancel the ratio phi(q)/q of integer and prime progression sizes. For each retained nonzero d=v-u, write V_d=prod_{p<=z,p not dividing q}(1-g_d(p)), g_d(p)=nu_d(p)/(p-1), nu_d(p) the number of nonzero roots of m^2=d mod p. M_q is the prime count in the fixed progression. The large-prime dimension-one model and integer dimension-two model are made as accurate as needed by the same order of choices (fixed tolerances and partition, then sufficiently small fixed delta and epsilon, then X large). No claim of an o(1) Gallagher error at fixed epsilon is needed.

Set z=X^a, y=X^b, mu=2.0001, rho=.0001, integer level B=.9999. Let A be the large-prime linear-sieve exponent. The lower bound for the number S_d(z) of prime roots surviving z is M_q V_d [f_1(A/a)-eta] with eta=.0001, after the distribution and model errors; when using the signed remainder alternative below, retain the exact distribution remainder separately and spend eta only on the model/other errors.

For the weighted sum of survivors also divisible by p, z<p<y, let t=log_X p. Two upper coefficients normalized by M_q V_d g_d(p) are available:

    L(t)=F_1((A-t)/a)          when A-t is bounded below by a positive constant;
    H(t)=exp(-gamma)/(a sigma_2((B-t)/a)).

The first is the linear upper sieve from section 2 of FOUR-FACTOR.md, and its total support modulus including p is at most X^(A+rho). The second is the integer Selberg upper sieve from section 3, with level X^B/p, requiring no stronger prime distribution. Both model coefficients are nondecreasing in t. For each of finitely many cells [l,r] of a uniform rational grid in [a,b], choose the smaller of the rigorous upper enclosures for L(r) and H(r), permitting L only if A-r>=.01. This avoids any limiting zero sieve level. The cell's whole contribution to the weighted integral is at most

    (r-l)(1/l-1/b) min(eligible enclosures).

The actual prime measure approximation by dt/t applies to this fixed finite partition (including its fixed endpoints and weights). Using either valid sieve on each cell and summing is legitimate; each p is counted once and only once. The upper errors may be made collectively <=eta, with the weighted distribution errors handled as in the previous proof or retained exactly in section 4. The elementary integer Selberg errors are still bounded by the sum over all p<=X^b of O(X^B/p log^C X), negligible compared with M_q V_d. The bounded number of primes in Rosser weights and finite-partition argument of the previous conditional proof apply for A<1. No extra distribution level is needed for the large-prime character approximation.

Let I be the resulting rigorous upper integral. For target R=3 or 4 take the positive Richert weight on a surviving integer

    R+1 - mu/b - sum_{z<p<y,p|r}(1-log p/log y).

The constant R+1-mu/b is positive for all three parameter rows. For a squarefree r, its Omega is at most log(r)/log(y) plus the displayed sum, and log_X(r)<mu for all sufficiently large X. A positive weight therefore implies Omega(r)<=R. The sufficient threshold is

    T=mu/b-1 + (I+eta)/(f_1(A/a)-eta) < R.

With T<R the weighted main term has fixed positive margin. Removing repeated large factors and all shared/private-factor failures is allowed by the previous uniform bound in 4e51ec193b4f074e44fffdafb2c8a8e3d7c869ab: at the present fixed power cutoff the exceptional set has size O(X^(1-c) log^C X) for some c>0, hence o(M_q V_d) uniformly in d. The earlier normalized two-event upper sieve at a smaller fixed cutoff uses only BV and gives a uniformly bounded second moment for the candidate average. Cauchy-Schwarz then gives the desired positive proportion of prime roots for every supplied u, as in the prior P4 proof. The original robust matching arguments can also use the same per-displacement positive lower main term under the stated EH hypotheses.

## 3. Exact certificates

All decimal parameters in this table are exact rationals.

| Target | A | a | b | total prime level | Python directed upper T | independent BigInt upper T |
|---|---:|---:|---:|---:|---:|---:|
| unconditional P4 | .4998 | .104 | .595 | .4999 | 3.9981196254262968101003 | 3.9981806135157060870670 |
| conditional P3 | .708 | .137 | .705 | .7081 | 2.9918108185995328341896 | 2.9918488761862593021421 |
| conditional P3 | .718 | .170 | .697 | .7181 | 2.9917915512027292190950 | 2.9918289991469574333488 |

The two P3 bounds are below 2.992; the P4 bound is strictly below 4. For the second row EH(.709), and for the third EH(.719), imply the requisite weighted root remainder by the exact argument of section 1 of CONDITIONAL-P3.md (fixed q absorbs the spare exponent, at most 2^omega(k) roots, divisor moment plus Cauchy-Schwarz). The unconditional first row uses ordinary BV below .5.

The recurrences in both verifiers use F_1 decreasing, f_1 increasing and H_0 increasing, H_0(t)=sigma_2(2t), with the explicit elementary base segments. In the linear recurrence (sF_1(s))'=f_1(s-1), (sf_1(s))'=F_1(s-1), right/left endpoint monotonic bounds give the displayed outward recurrences. The Selberg denominator uses H(s)=8 exp(2gamma) sigma_2(s) and (H(s)/s^2)'=-2 H(s-2)/s^3 for s>2, H(s)=s^2 on (0,2]. Integrating 2/s^3 exactly on each mesh interval and bounding the monotone H(s-2) by its endpoints encloses H(s)/s^2. This gives the SU upper bound. Both verifiers independently enclose gamma with H_n-log n-1/n < gamma < H_n-log n, using the atanh log series with a positive geometric tail and exp series with its positive tail. They do not share numerical constants or floating arithmetic. Python uses 450000 recurrence rows and 317200 cells (98200+113600+105400); BigInt uses 360000 recurrence rows and 158600 cells. Python source/output exact local Git blob hashes are f51f7d7f0709e669148466858d01b108145896d8 and e6dbac04281ea97f794d524e8601f2ac2555b331; the committed readbacks match. Numerical exploration for selecting parameters is not evidence; the final inequalities are exact integer bounds.

## 4. A narrower sufficient distribution target: one-sided average of sparse signed sieve remainders

Here is a concrete alternative to EH for the two conditional P3 rows. It can hold even if some individual displacement counts are badly distributed. Fix one supplied u and take the retained deep candidate set D(u,X), with the protected index cylinder and possible one exceptional squareclass deleted as in FIXED-PROGRESSION-P4.md. It has cardinality Theta(log^2 X) and consists of distinct d. Let N_d(k) count the actual prime roots m in (X,2X], m=a0 mod q, k | m^2-d, and define the exact remainder

    R_d(k) = N_d(k) - M_q prod_{p|k} g_d(p)

for squarefree k coprime to q. In particular R_d(1)=0. The root classes that are not units make no contribution for these k<X and m>X.

Use the exact vector-sieve lower weights on the primes <=z:
    
    lambda^-(k) from L0 U1+U0 L1-U0 U1,

where multiplication here means convolution over the disjoint prime ranges <=w=X^delta and w<p<=z. U0,L0 are the small-prime fundamental-lemma weights of level X^rho and U1,L1 the large-prime linear weights of level X^A. For p in a linear-selected cell use the upper convolution lambda^+_p(k) from U0 U1,p with large-prime level X^(A-log_X p). These are ordinary explicit sieve weights, not weights defined in terms of the unknown prime residuals. If a construction chooses weights depending on d, retain that dependence throughout the following definition; no uniformity of coefficients in d is required. The support products are squarefree, and all their factors are <=z.

Put c_R=R+1-mu/b (R=3 in this section), w_p=1-log p/log y, and define the signed functional

    E_d = c_R sum_k lambda^-(k) R_d(k)
          - sum_{p in linear-selected cells} w_p sum_k lambda^+_p(k) R_d(pk).

The first sum only uses z-smooth squarefree moduli <=X^(A+rho). In the second sum pk has exactly ONE prime factor >z, namely p, with z-smooth cofactor, and also pk<=X^(A+rho); in particular the choice of p in that modulus is unique. No modulus from an integer-Selberg-selected cell enters the functional. Thus the required distribution information is a signed average supported on a specified subset of smooth and one-large-factor moduli, not a maximum over all reduced residue classes or an absolute sum of individual errors. The high-prime integer subtraction already has an unconditional bound.

A sufficient hypothesis for every supplied u (uniformly as X grows) is just

    (1/|D(u,X)|) sum_{d in D(u,X)} E_d/(M_q V_d) >= -1/200

for all sufficiently large X. In fact the analytic model main-term margin is

    (f_1(A/a)-eta)(3-T) > .98 * .008 > .0078

for each P3 row, using the certified f lower enclosures and T<2.992. This exceeds 1/200. The actual weighted sum for a single d is bounded below by M_q V_d times this margin plus E_d: expand the lower/upper vector-sieve weights against the exact N_d(k), retaining the signed remainders, and use the unconditional integer upper estimates on the remaining cells. Thus the *averaged* normalized actual weighted sum is strictly positive under the displayed hypothesis; no pointwise remainder bound is used. A nonqualifying squarefree survivor has nonpositive weight, a qualifying survivor contributes at most c_R, and the exceptional nonsquarefree/private-root contribution to the normalized mean is o(1). Therefore the normalized candidate indicator count has expectation bounded below by a positive constant. Its unconditional second moment is the previously established one, so a fixed positive proportion of prime roots have an eligible P3 residual. This is precisely the original per-supplied-offset conclusion, conditional on the new averaged signed input.

For the weaker goal of a positive proportion of original offsets on a positive proportion of prime roots it even suffices to impose the same single signed inequality averaged jointly over the retained supplied rectangle and its candidate sets, with the appropriate |D(u,X)| normalizations. Uniform normalized second moment per supplied shift implies a bounded second moment over the product population; the positive incidence count and bounded eligible total O(log^2 X) then yield both positive proportions. In that version there is no requirement for any particular supplied offset to have a good signed error. This is a reduction to a potentially tractable averaged distribution problem, not a proof of that problem. Absolute weighted EH implies the signed bound by the earlier divisor-count argument, but the converse is not asserted; cancellation of large positive and negative errors is explicitly allowed.

## 5. Boundary and next mathematical step

The actual distribution functional in section 4 would need a new estimate for the thin Fibonacci displacement family. Existing quadratic Brun-Titchmarsh upper bounds (Wu–Xi, arXiv:1603.07067) and the P4 theorem for fixed irreducible quadratics (Kao, arXiv:1606.03505) do not furnish it. The unconditional P4 cutoff improvement remains an inherited written analytic deduction, not an independent proof of its analytic prerequisites or a Lean theorem. The factor count is unchanged unconditionally, and even unconditional P3 would not prove a genuine prime at every prescribed root. Do not submit this auxiliary result as the original registered A154258 statement.
