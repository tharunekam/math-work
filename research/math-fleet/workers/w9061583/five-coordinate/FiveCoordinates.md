# A five-coordinate integer certificate for the H4 prefix obstruction

For a prefix set T contained in [0,328], write k for its size, r_s for its ordered sum counts, and d_h for the number of ordered pairs with positive difference h. Assume 0 and 1 belong to the set, [0,328] is covered and every ordered sum has at most seven representations.

The finite accounting identities give sum r_s = k², sum (r_s mod 2) = k, and E = sum r_s² = k² + 2 sum d_h². The Gram bound checked for every unordered pair is

    F_a · F_b ≤ W_|a-b| - t - L_(a+b) + delta.

Summing it over T × T gives a nonnegative left side, since it is the sum of five squares. Write X = sum L_s r_s. This gives (t-delta)k² - W_0 k + X ≤ 2 sum W_h d_h.

For each h, use the nearest integer to W_h/(2K) to obtain C_h = max_{d in Z} (W_h d - K d²). The two adjacent inequalities checked by the script prove the maximum by discrete concavity. We obtain

    (K+t-delta)k² - W_0 k + X - 2 sum C_h ≤ K E.

For each s let B_s be the least value, among the admissible counts r, of K(6r + 7(r mod 2) - r²) + (L_s-v)r - w(r mod 2). The count is positive at s ≤ 328 and even at odd s. It is at most min(7,s+1,657-s). At s=0 and 1 the counts are exactly 1 and 2, and at s=2 the count is odd. Thus

    sum B_s ≤ (6K-v)k² + (7K-w)k - K E + X.

Elimination of E and X gives

    8399327 k² - 32902248 k - 22686765049 ≤ 0.

At k=54 the left side is 28951091. The first difference thereafter is positive. This proves the H4 band. The calculation uses a second set of integer features and has five coordinates per point. The main sixteen-coordinate candidate and the canonical Lean verdict are tracked separately.

Run `python verify_five.py` in this directory to replay the signed arithmetic and every table check using Python integers.
