# Stability of the 40-point example

Number the sites from 0 to 89. Let W be Cariboni’s tabulated 40-point example, using the same translation as the W128 proof. If at most six members of W are missing from a progression-free selection, its size is at most 40. The following counts are from an exhaustive integer replay. This is a local result on the original interval. A stock Lean proof of the unrestricted bound remains open.

| Missing points of W | Deletion sets | Deletion sets that pass the first filter for size 40 | Distinct 40-point selections |
|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 |
| 1 | 40 | 0 | 0 |
| 2 | 780 | 0 | 0 |
| 3 | 9,880 | 7 | 1 |
| 4 | 91,390 | 82 | 2 |
| 5 | 658,008 | 1,041 | 4 |
| 6 | 3,838,380 | 10,143 | 5 |

For each deletion set D, the program visits every point outside W. A four-term progression with three retained points immediately rules out its fourth point. There are 263 such progressions before any deletions. The program maintains their counts as D changes. When enough outside points survive, a second search tries every admissible addition and checks all original progressions through each newly selected site. Equality is counted only at complete leaves. If more than 40 points have already been selected the branch immediately registers a counterexample. The replay found zero counterexamples at every depth.

An additional structural certificate uses only positive assumptions. The 25 sites in `domination.json` force each of the 50 sites outside W to be absent. Each excluded site has its own arithmetic progression with three selected sites. This gives an entire family of selectors with W as its unique maximal member.

Run `node witness-ball.mjs 6` and compare the output with `radius6.json`. The neighboring maximizers and the certificate of the forced zeros are independent of the earlier two-ended boundary calculation.
