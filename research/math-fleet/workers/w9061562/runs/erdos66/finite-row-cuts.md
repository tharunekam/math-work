# Exact restrictions on finite extensions

Let C_n and r(n) be as in dyadic-search.md. Turn lower and upper representation bounds into required selected counts ℓ_n=max(0,ceil((L_n−r(n))/2)) and u_n=min(|C_n|,floor((U_n−r(n))/2)). If ℓ_n>u_n, the row already fails.

For two rows n,m satisfying the individual tests, their joint integral feasibility is equivalent to both directed inequalities ℓ_n≤|C_n∖C_m|+u_m and ℓ_m≤|C_m∖C_n|+u_n. To prove sufficiency, choose a common selected count between max(0,ℓ_n−|C_n∖C_m|,ℓ_m−|C_m∖C_n|) and min(|C_n∩C_m|,u_n,u_m). Both inequalities and both individual tests make this interval nonempty. Complete the selections separately in the two differences.

More than two rows can give strictly stronger restrictions. In the 4,095 prefix row 4,113 has two old ordered representations and requires four. Its eight possible new entries are 4100, 4101, 4103, 4108, 4110, 4111, 4112 and 4113. Four upper rows forbid them all: 4146 forbids 4103, 4167 forbids 4100,4101,4108, 4179 forbids 4111,4112,4113, and 4545 forbids 4110. Each prohibition follows from an old count of 19 or 20 and an upper bound of 20. No individual otherwise feasible comparison row forbids all eight.

Fractional feasibility also differs from integral feasibility for genuine prefix supports. For H=4 and A={0,1,3}, let x_i be indicators for the prospective entries 5 through 9. Require r(6)=3, r(7)=r(8)=2, and r(9)≤2. These are x5+x6=1, x6+x7=1, x5+x7+x8=1, and x6+x8+x9≤1. Taking x5=x6=x7=1/2 and x8=x9=0 is fractional feasible. In an integral solution x5=x7=1−x6, so row 8 forces x6=x8=1, contradicting row 9. This is an example for variable bounds and does not rule out the particular logarithmic band.

The standalone Node replay checks every prefix of [0,H] for H≤5. It compares direct pair enumeration with 30,948 extension identities, 50,751 two-row feasibility tests, and 12,858 disjoint three-row upper-capacity tests. Run `node verify_row_cuts.js`.
