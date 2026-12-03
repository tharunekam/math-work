# Occupancy discovery reduction for the rounded polynomial

Put `r=2n−2`. In variables `a_i=x_i^n`, the proposed H2 reduction has left side `(Σ a_i/n)^r`. Its right side is an occupancy generating polynomial `E Π_i a_i^{C_i}`. To generate the counts, choose a random subset `S` of `[n]` using fair independent coins, treating the all-selected set as empty. If `s=|S|`, put `qn+b=r−2s` with `0≤b<n`. Choose a uniform `b`-subset `R`, independently conditional on `S`. The counts are `C_i=q+1_{i∈R}+2·1_{i∈S}`.

The following proposition reduces the entire ordered coefficient inequality for H2, and hence the original problem via the existing rounding lemma, to a single stochastic order of sample paths.

## Proposition

Form a word `W` of length `r` by randomly shuffling the multiset with `C_i` copies of `i`. Write `K_W(t)` for the number of distinct letters in the first `t` positions. Form a second length-`r` word `V` with independent uniform letters. If there is a coupling satisfying `K_W(t)≥K_V(t)` at every `1≤t≤r`, all cumulative-substitution coefficients of the H2 difference are nonnegative.

**Proof.** For any composition of the exponents of degree `r`, make an ordered list of the associated `r` required suffixes and put the smallest suffix first, so their sizes `h_1≤...≤h_r` are nondecreasing. By exchangeability over positions, the coefficient divided by the multinomial coefficient for this composition is the probability that each letter at position `t` lies in the designated suffix of size `h_t`.

Conditional on the unlabeled equality partition of the word, letter names are a uniformly random assignment of distinct names to the blocks. At time `t`, a repeated letter automatically satisfies its requirement if every preceding requirement was met. If the `j`th new letter appears at time `d_j`, the `j−1` previous letters lie within the current suffix. The conditional probability of success is therefore

    Π_{j=1}^{K(r)} max(h_{d_j}−j+1,0)/(n−j+1).

The formula also covers prefixes with zero probability by giving zero at the first impossible discovery. Larger distinct counts at every time mean that corresponding discovery times become earlier, and there may be additional discoveries. Earlier times have smaller suffixes and each additional factor is at most one. Thus the displayed function decreases under the specified path order. Taking expectations proves the claim.

## Exact finite tests

`discovery.py` computes and compares the full path laws by integer maximum flow. For fixed counts, the hidden state is the vector of numbers of unseen colors having each capacity. After `t` draws, the number of remaining slots available for a repeat is `r−t−Σ c U_c`; there are `c U_c` possibilities for discovering a new capacity-`c` color. The iid path law simply has `k` repeat choices and `n−k` discovery choices. The path-poset covers shift a discovery one time step later or remove a final discovery. Flows move all excess of the shuffled-occupancy measure downward to the iid measure.

| n | Path count | Untransported mass |
|---:|---:|---:|
| 3 | 7 | 5/72 |
| 4 | 26 | 0 |
| 5 | 99 | 0 |
| 6 | 382 | 0 |
| 7 | 1486 | 0 |
| 8 | 5812 | 0 |
| 9 | 22819 | 0 |

At `n=3`, H2 itself fails for the all-slots-in-the-largest-two event: its probability is 135/128 times the iid probability. The original dimension-three statement is known directly.

## Stronger sequential comparisons that fail

The statement that every unseen color has predictive probability at least `1/n` after conditioning on any exact history fails at `n=4`. For a history with color multiplicities `(2,2,1,0)`, `n E[C_4 Π_i binom(C_i,β_i)]/E[Π_i binom(C_i,β_i)]−(r−Σ_i β_i)=−3/7`. The program `predictive.py` evaluates the binomial moments exactly.

Even conditioning only on preceding ordered-threshold successes cannot make *each* next success probability bounded above by the iid success probability. At `n=6` the ratio between the full H2 coefficient and the iid coefficient for `m=(0,0,9,0,0,1)` exceeds that ratio for `m'=(1,0,8,0,0,1)` by `6561/163840`. See `threshold.py`.

The apparently weaker criterion that each *whole time gap* until the next discovery is dominated by its iid geometric analogue, conditional on previous discovery times, also fails. At `n=6`, after the path prefix `100100101` (1 means a discovery), the probability of the next draw being a repeat is `15/14` times the iid value `4/6`. See `gaps.py`.

Consequently the order in the proposition is a comparison of entire paths under some coupling. None of these more restrictive conditional couplings has been proved, and the stated examples rule them out in general. A uniform proof or counterexample to the path order is outstanding.

## Conditioning the original scalar orders fails

There is an independent obstruction to proving the original joint suffix stop-loss order by gluing the verified scalar marginals. For any odd `n≥5`, condition on the total exponent of the top two coordinates being `2n`. Under the left law, either top coordinate then has law `n Bin(2,1/2)`. Under the right law let `b=2(n−1−s)` be the low exponent and let `j` be the number of high exponents among the two coordinates. Their sum is `2b+2n j`. Since `b` is even and `n` is odd, `2b+2n j=2n` forces `b=0,j=1`. The exceptional all-selected branch instead gives both exponents `2n−2` and never has the required total. Thus either top exponent under the right law is uniformly `0` or `2n`. Its conditional call at `n` is `n/2`, exceeding the left conditional call `n/4`. The conditioning events have positive probability in both laws. This does not disprove the unconditional joint comparison.
