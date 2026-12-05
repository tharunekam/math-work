# A two-sided equivalent of the critical B₃ problem

Let T be a B₃ set of positive integers, and partition it arbitrarily as U⊔V. Then
\[
                B=\{4u:u\in U\}\cup\{1-4v:v\in V\}
\]
is B₃ in the ordinary additive group of integers.

Indeed, reduce an equality of triple sums in B modulo four. Each term from the second block contributes residue one, and each term from the first contributes zero. The numbers k of negative-tagged terms therefore agree on both sides, since 0≤k≤3. Cancel the k units, move the negative terms to the opposite sides and divide by four. Each resulting side is a sum of exactly three elements of T, namely 3−k elements from U and k from V. Its original T-multiset is unique by B₃. Because U and V are disjoint, it identifies the U and V portions separately. Undoing the transposition proves equality of the original signed triples.

Take U to consist of odd-ranked members of T in increasing order and V to consist of the even-ranked ones. For every integer N≥1,
\[
  |B\cap[1,4N]|=\lceil T(N)/2\rceil,\qquad
  |B\cap[1-4N,-1]|=\lfloor T(N)/2\rfloor .
\]
Thus a one-sided B₃ set of positive lower cubic density would produce a two-sided B₃ set with positive lower cubic density on both rays and a count discrepancy at most one at all matched endpoints. Conversely either ray of any such B₃ set, reflected if necessary, already gives a one-sided counterexample. All integer intervals in the counting identity may be interpreted as closed.

The same lift works for any order h≥2, replacing four by h+1; equality of h-term sums again forces equality of the numbers of tagged terms before transposition. Two-sided balance is a reduction in the search for an obstruction, not a contradiction in itself.
