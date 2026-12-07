# All positive inputs of charts with two ordinates through 100,000

Suppose that three distinct positive coefficients and six distinct positive integral inputs make $(1+ax)(1+bx)(1+cx)$ a square. At most one of the six positive square roots can be at most 100,000. This holds for the original, possibly unreduced coefficients: replacing them by their primitive reduction and multiplying all inputs by their common gcd preserves every ordinate.

| Number of positive integral inputs on the primitive chart, over all sizes | Primitive charts with two positive ordinates at most 100,000 |
|---:|---:|
|2|4,111|
|3|848|
|4|76|
|5|7|

The seven five-input charts are (1,2,53), (1,5,26), (1,10,1407), (1,24,97), (1,55,276), (1,84,10333), and (5,24,3749). These are recoveries of known marked models. The four accompanying data files give all 11,105 positive input–ordinate pairs and the 26,043 terminating arithmetic square-class records. No size restriction on any other input, ordinate, or coefficient is needed.

## Complete starting set

At an ordinate (y) factor $y^2=uvw$ with $1<u<v<w$. The only primitive coefficient chart and its original primitive input are forced: put $x=\gcd(u-1,v-1,w-1)$ and divide each of the three differences by (x). Each possible positive chart occurs in this enumeration. Conversely each factored row gives its indicated mark by exact multiplication. Invoke the earlier exact `ordinateRange(1,100000,2)` enumeration, which visits 22,103,579 strict factorizations and carries out 9,815,852 supplemental cubic tests. Deduplicating its two-mark chart list yields 5,042 triples. The cubic is strictly increasing on the positive integers, so distinct positive ordinates and distinct inputs give identical multiplicities. [Original census and verifier](verify-ordinate-census.mjs)

## Solve all remaining inputs

Run the existing `genericCover([a,b,c])` on every chart. Its square-class decomposition and paired or single Pell certificate exhaust every positive integral input when the call terminates. All calls terminated. Of the 5,042 charts, 259 have prior complete certificates in the three-small-ordinate or large-ordinate-control archive; the other 4,783 were solved here. The verifier reproduces the seed list, opens each of the 26,043 class records through the original fixed-fiber routine, compares all outputs, and squares every listed ordinate by integer arithmetic. The four JSON file hashes in the summary bind the serialized arrays, excluding their trailing newline. The retained six regeneration tranches totaling 1,583 curves agreed byte-for-byte with their earlier independent execution. [All-height solver](../../sadowski-special-fibers/verify_generic_norm_cover.mjs) · [Full replay](verify-two-small-ordinates.mjs) · [Counts and hashes](two-small-ordinates-summary.json)

Combined with the earlier three-ordinate classification, the third smallest ordinate on a six-input curve exceeds 1,000,000. The separate least-common-multiple theorem proves that the lcm of its six positive ordinates exceeds 100,000,000.
