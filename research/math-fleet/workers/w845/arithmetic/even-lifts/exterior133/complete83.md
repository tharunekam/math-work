# The exterior degree-133 signing with five odd rows fixed through 83

This signing first departs from the reference at weighted degree 28. Through degree 83 its odd-weight rows differ at weights 28, 35, 42 and 49, all in row 7. The fixed-odd projection yields 16 candidate output sign patterns before the exact determinant test, two exact flat output patterns and respectively 489 and 996 raw even-row lifts. All 1,485 lifts were tested with all nine later rows free. The necessary distance conditions are at least four odd changes by weight 91 and seven by 105 relative to the reference degree-135 signing, because an odd sign has changed before 68. They are recorded in the odd-agreement folder.

The first pass exhausted 1,424 raw prefixes, the second exhausted 57 more, and all four final prefixes closed with 394540, 355790, 395636 and 355002 visits, in the order of the stage-three receipt. None admits a degree-136 extension. This particular set of odd rows is therefore excluded. The nine-row existence question remains open.

Run `node changed-output-83.js input133.json request.json` using the requests contained in the numbered stage receipts. Compare the full list of selected raw prefixes at each stage. Only capped prefixes pass on to the next.
