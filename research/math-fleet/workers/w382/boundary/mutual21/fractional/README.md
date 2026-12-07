# Fractional crossing-progression cover

Each of the 4,433 rows in `crossing-residuals21.tsv` specifies two 21-point halves in a fixed orientation. Among the arithmetic progressions present in these boards, 337 distinct progressions have two sites in each half. The replay tests all four-term progressions on each physical board and confirms that every progression present has this form.

Give each progression a nonnegative weight and require each board to receive total weight at least one from its progressions. The minimum sum of the weights is exactly

`28027612604008205531801852 / 1112321132514347555943083`.

The primal certificate places positive weights on 152 progressions. The dual certificate places positive weights on 153 boards, with total board weight at most one for each progression. For any fractional cover, multiplying each board constraint by its dual weight and summing gives a lower bound on the cost of that cover. Both certificates attain the fraction above. The replay verifies every inequality and the equality of the two objectives using integer arithmetic.

Consequently, any integral cover of these rows requires at least 26 progressions. The recorded 35-progression cover gives an upper bound. The integral minimum is open in this work. The domain here is the recorded residual table. Certifying that every possible balanced pair survives to that table or is excluded earlier is a separate part of the 90-site theorem.

Run `node replay.mjs` from this directory or pass the script path from the repository root.
