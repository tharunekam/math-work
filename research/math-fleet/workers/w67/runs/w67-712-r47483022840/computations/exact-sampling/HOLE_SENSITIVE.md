# A stronger cloning objective for the five-hole equality case

The formal module `FleetHelpers/HoleSensitiveCloning.lean` adds six kernel-checked
lemmas to the signed-score cloning argument. All six exports use only
`propext` and `Quot.sound` on the official Lean 4.33.1 toolchain.

The module first proves linearity of the position-subword sum for arbitrary
integer coefficients. The combined triple score `5σ−η`, where `σ` is the signed
score and `η` is the hole indicator, consequently has total `5F−H`.
Its ordinary, fork and hole values are 5, 0 and −6.

From `F ≤ 161`, `H ≥ 0`, and the implication `F = 161 → H ≥ 5`, integer
arithmetic gives `5F−H ≤ 800`. A candidate with `F = 161` and `H = 5` attains
this upper bound, so every clone replacement satisfies the corresponding
maximality inequality.

For signed vertex degrees `r_i = 37+s_i` and hole degrees `h_i`, the weighted
vertex degree is `5r_i−h_i`. The new replacement inequality is therefore

\[
q'_{jj}\le q'_{ij}+5(s_i-s_j)-h_i+h_j.
\]

Let `d_j,e_j` be the outgoing and incoming degrees, and let `a_ij,a_ji` be the
two directed arc indicators. For pair fork and hole counts `f_ij,h_ij`, the
count identities give

\[
g'_j=11d_j+6e_j-6(n-1),\qquad
\gamma'_{ji}=6a_{ij}+11a_{ji}-6,
\]

\[
q'_{ij}=5(n-2)-5f_{ij}-11h_{ij}.
\]

The formal arithmetic rewrite yields

\[
11d_j+6e_j+5f_{ij}-6a_{ij}-11a_{ji}
\le 11n-22-11h_{ij}+5(s_i-s_j)-h_i+h_j.
\]

At order thirteen the constant on the right is 121. The source carries each
count and maximality premise explicitly. The premise excluding equality with
fewer than five holes depends on the separate finite classification and its
three-hole and four-hole exclusions. Their complete combinatorial integration
with Lean remains pending. The original Erdős 712 theorem remains open.
