# Independent review: unequal-length profiles with any common flat height

Reviewed `../frontier/COHERENT_FLAT_THREE.md` (SHA256
`8e54f76c06a9f8be4eebd28771c5d254dca13feafd84d733921d373b4da8d2fe`)
and `../frontier/coherent_flat_three.py` (SHA256
`c97531dd7c7f2d798a1903af9305a6970b26617b6880b437bfa5f6dd1f0e0960`).
The mathematical extension and direct constructors pass review; no defect
was found.

The single-gap deduction is justified by the signature, rather than by an
unstated common length assumption. A word of length one has first=last=M
and a single maximum. Any longer word starting and ending at M has two
different maximum positions. Thus the other two words must have length one
as well, and all three Y sequences are empty.

In unequal-length Middle-Nest, the chosen AB maximum has the same height as
the maximum of the whole AC copy. If the AB host is not its final gap, the
following AB-Y interval exists and accommodates all BC-X gaps. When h is
strictly larger than M, the closing physical B gap restores the exact
height h after the BC marks are exhausted. If the chosen host is final,
the single-gap case has already been excluded, so its preceding Y interval
exists. It is seeded with h before BC begins; the remaining BC marks are
at most h. Neither construction equates AC and BC cut counts.

For finish-tail nesting, q belongs to AB and p to BC. The possible q=0 and
p=last-BC boundary cases are explicitly present in the event loops. AC's
tail still attains M whenever q>0, because its common first height is then
below M. If AB ends before BC's residual suffix, terminal AB permits B;
terminal AC permits C until BC also finishes. Thus that suffix remains
legal even when there is no pending AB-Y height to bound it.

For finish-prefix nesting, failure of the first endpoint test ensures q,p
are positive. A final q hosts the whole AC copy and shares A's final marks;
the nonfinal branch instead hosts AC's proper prefix and uses its last gap
for the remaining AB suffix. When p is BC's final gap, there is exactly one
remaining B cut after the host opens, and that cut closes BC without
requesting a nonexistent C successor. Both AB and AC independently reach
their terminal clocks before this final BC suffix.

The hard h=2 five-phase argument uses the already reviewed separate-profile
A maximum identities. The common suffix statistic 2 supplies a BC gap of
height 2 after the last BC gap of height 3. Choosing p=last 3 and t=last 2
gives `p<t<m_BC` and bounds every later BC gap by 2. The extra middle and
suffix BC loops therefore fit the correct pending B-Y intervals. Every C
gap is 2, irrespective of its two different mark counts. No cross-profile
comparison of a, q, s, p, or t is used.

The `42 × 3 = 126` bound is a conservative bound on completed-profile
signature values. It gives neither a bound on any cut count nor permission
to select future cuts during adaptive play. The reviewed theorem and code
preserve this scope and do not assert general nonconstant-Y, online, or
ordinal partition conclusions. No Lean proof of the complete constructor
is claimed by this review.
