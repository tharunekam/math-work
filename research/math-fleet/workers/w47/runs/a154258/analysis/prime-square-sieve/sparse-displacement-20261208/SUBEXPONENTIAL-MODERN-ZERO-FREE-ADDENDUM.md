# Two-sided refinement from the 2026 uniform zero-free results

This addendum preserves the fully classical, exception-sensitive argument in SUBEXPONENTIAL-ONE-SIDED.md (e0cf229ffd0851a565b2a10a9400141f1fa208ab). It isolates the consequences of two recent external results; neither is claimed to have been independently kernel-replayed by W47.

## Direct Landau–Siegel exclusion

The October 1, 2026 preprint "Uniform exclusion of Landau–Siegel zeros" states that there exists an absolute c>0 such that every real zero beta in (0,1) of a primitive nonprincipal real character of conductor q>=3 satisfies (1-beta)log q>=c. Primary source: https://github.com/openai/math/tree/main/preprints/Uniform-exclusion-of-Landau-Siegel-zeros-October-1-2026 . Terence Tao's October 19 exposition explicitly reports that the Siegel-zero problem has been solved in several ways and presents a sketch of Ben Green's simplification: https://terrytao.wordpress.com/2026/10/19/a-sketch-of-the-proof-of-non-existence-of-siegel-zeroes/ . This direct result, not the much stronger quasi-Riemann assertion, is sufficient to remove the exceptional character in the classical proof.

Indeed, fix c_1 also smaller than c. For every q<=Q, every real zero satisfies 1-beta>=c/log q>=c/log Q>c_1/log Q. The exception set in the preceding proof is therefore empty on EVERY scale. All remaining estimates, including the elementary sieve and the exact stabilized dictionary, are unchanged.

Consequently, with this published external theorem as input, for every a<1/5 and every sufficiently large X all but O_a(X/(log X)^(1+delta)) prime roots in (X,2X] have no eligible prime witness within exp((log m)^a) of m^2, simultaneously for ALL original eligible offsets u (including the entire H2 shell). The same conclusion holds in relative natural density among prime roots by dyadic summation. There is no dependence on GRH and no restriction to a selected subsequence or side.

## Stronger statement from any uniform zero-free half-plane

The following is a separate implication, conditional on the stated uniform zero-free strip. It does NOT require full GRH. Suppose that every primitive nonprincipal real Dirichlet character has all nontrivial zeros of real part <=1-kappa for some absolute kappa>0, uniformly in conductor and height. (Only real characters are needed.) The September 30 and October 5, 2026 OpenAI quasi-Riemann preprints announce such statements with kappa=1/8 and 1/12 respectively:
https://github.com/openai/math/tree/main/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026
https://github.com/openai/math/tree/main/preprints/The-Quasi-Riemann-Hypothesis-October-5-2026
Tao's above exposition notes that the stronger analytic arguments were still being digested. Keep the implication explicit; no independent verification of these preprints is claimed here.

For any q<=4 exp(L^a), take T=max(2,t), rounded to a good height. The uniform strip and functional equation give |rho|>=kappa for low zeros and sum_{|Im rho|<=T}1/|rho|=O_kappa(log^2(qT)). The usual explicit formula (with no exceptional constant) gives

    psi(t,chi) <<_kappa t^(1-kappa) log^2(qt) + log^C(qt)

for a fixed C; allowing harmless extra powers of log changes nothing. After removing prime powers, this is exponentially small relative to t whenever exp(L^b)<=t<=exp(L^g) for ANY fixed b>0, g<1, because log(qt)=O(L^max(a,g)). Thus we can take b arbitrarily close to zero independently of a. The earlier Bonferroni/dictionary argument yields exception count O(X/L^(2g-b-4a)). Choose g<1 and b>0 with 2g-b-4a>1, possible precisely for a<1/4. This proves the same full two-sided density-one obstruction up to exp((log m)^a) for every a<1/4, conditional only on the uniform strip, not GRH.

Neither refinement proves A154258 or its unrestricted H1/H2 children: large residual displacements remain completely available. These are analytic search-limit theorems with explicit external dependencies, not registered proof filings.