# A row-by-row check of cyclic orders

The row-by-row verifier checks all choices of the 17 prime progressions modulo 75 in **4,888 recursive calls**, with 330,099 optional translated masks tested. Run `node row_cover.js case 75` to reproduce `row-cover-75.json`.

Fix the number \(k\) of rows in a hypothetical deficient family and its least prime. Normalize that prime's progression to start at zero, with occupied set \(B\). At most \(r=k-1-|B|\) further sites are available. For every other eligible row, list all translations and their missing sites relative to \(B\). Discard any missing mask of cardinality greater than \(r\). A row with a translate contained in \(B\) can immediately contribute one supported label.

The recursive state tracks the remaining rows, how many labels are still required, and the extra sites already used. For a row, try every distinct feasible missing mask or skip the row. When a translate is already supported, count the row immediately without adding sites. Replacing any other choice for that label by the supported translate leaves every later choice available and can only decrease the final union. If a state failed when fewer labels were required, the same extra sites also fail when more are required. No connectedness or reflection assumption enters this proof. Every negative result reconstructs actual translated rows.

