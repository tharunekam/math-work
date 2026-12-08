# The ten-site exceptional profile in a capped eleven-site parent

Let an eleven-point planar configuration have at most five distances, each of multiplicity at most thirteen. All five distances are needed for its 55 pairs. Suppose every ten-site deletion is classified in the published five-distance catalogue. Filtering its nineteen rows by cap thirteen leaves four. The following table lists the indices in the original 228-row `seven-distances/data/L10.json` and the frequencies in original color order.

| Original index | Frequencies | Shape used in this argument |
|---|---|---|
| 6 | 9, 13, 8, 12, 3 | Exceptional histogram E |
| 62 | 9, 9, 9, 9, 9 | Uniform U |
| 63 | 5, 10, 10, 10, 10 | Regular decagon D |
| 139 | 9, 9, 9, 9, 9 | Uniform U |

For every color of global frequency f, its eleven card frequencies sum to 9f: a pair survives exactly nine vertex deletions. The deletion frequency is at most f and its difference from f is the color degree of the deleted vertex.

**D and E cannot both occur.** Suppose deleting x leaves the regular decagon. Any other site then has degree at most three in any global hue: it has at most two neighbors on the decagon at that distance and at most one more at x. The vertex removed in an E card is distinct from x because the histograms differ. In the E card's own order, parent frequencies are at most 6,11,12,13,13 by restoring at most three to 3,8,9,12,13 and imposing the cap. These bounds already sum to 55, so equality holds throughout. The global six-fold hue therefore appears exactly three times in every E card and exactly five times in every D card, by the histogram and monotonicity. U is impossible since it would require nine. Eleven odd frequencies cannot sum to 9·6.

**E cannot occur without D either.** Let e be the number of E cards. Every remaining card has five entries equal to nine. Some global hue has multiplicity thirteen, since each E card has a thirteen. If exactly one hue globally has thirteen, it must supply the thirteen in every E card. Its total deletion count would be 9(11−e)+13e=9·13, requiring 4e=18.

Otherwise choose two different thirteen-fold hues. Every global hue has frequency at least nine. In fact, a hue of frequency at most eight excludes all U cards. If its frequency f is less than eight, its eleven E entries must all be three, requiring 9f=33. At f=8 the entries are each three or eight and their sum must have the form 33+5j, whereas 9·8=72 is not of that form. The other three global frequencies sum to 29 and are each at least nine, hence no remaining hue exceeds eleven. Thus the chosen two hues receive exactly twelve and thirteen in every E card, and nine and nine in every U. Their combined deletion sum gives 18(11−e)+25e=9·26, requiring 7e=36.

Only U and D remain. The odd-polygon deletion argument applies with k=5. Every global hue is eleven-fold and every deletion is U; all incident degrees are two. A centered regular nine-gon is excluded by its hub. The other U card is a punctured regular eleven-gon and its missing point is forced by three circular pins. This gives another physical proof of the capped eleven-site classification, conditional only on the ten-site classification and identification of its regular shapes. It uses no extra eleven-site extension catalogue.

[Source data](https://github.com/alonamit1729/planar-distance-sets/blob/f60293a1805d5574a842e128c09d9d1d884dc78c/seven-distances/data/L10.json) · [Canonical deletion mean receipt](https://github.com/tharunekam/math-work/commit/8e69f6ed030e33a2d51ec7af957793599f6367be) · [General capped-odd proof](https://github.com/tharunekam/math-work/commit/e38d9b062e4febd68863dcbd8986698fbe18ed53).
