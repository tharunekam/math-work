# A nine-factor signing with a period-four short row

For weights 1 through 9, multiply the series whose constant is 1 and whose subsequent signs are the strings in `rows` of the witness file. The signs first multiply to coefficients in {−1,0,1} at every unshifted degree from 0 through 121, hence through shifted degree 130. Their multiplicities for −1, 0, 1 are 28, 66, 28 respectively.

The starting ensemble fixed seven short rows through weighted degree 46. Row 2 repeats `--++` in positive multiplicities. Rows 3 and 8 alternate signs, negative first. Rows 4, 5, 6 and 7 are positive. Rows 1 and 9 were searched directly with just the first sign of row 1 normalized positive. Every row can vary after degree 46. The raw degree-121 word differs from the record degree-136 word at weighted degree 4. The first-stage degree-119 product differs from the record's at degree 53.

Run `node period-four-signing.js period-four-46.json period-four-121.json search` to recover the successive degrees 119, 120 and 121, including fresh BigInt convolution of the final product. Omitting `search` checks the certificate directly. The search through longer horizons is incomplete.
