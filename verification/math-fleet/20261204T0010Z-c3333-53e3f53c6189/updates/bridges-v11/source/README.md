# Adjacent-pair transpose proof repair

The earlier 4/69 run obtained 68 dependency reports and stopped on one error in the successor branch of the private lemma `pairsOK_at`. The compiler had two lookups in a list with two extra leading elements. The induction hypothesis supplied the corresponding lookups in the tail.

This revision rewrites the even and odd indices separately, applies the pinned core lemma `List.getElem_cons_succ` twice to each, and uses the same induction hypothesis. The source checker verifies that all bytes outside this private branch, including every catalog entry and public theorem, match the first adjacent-pair candidate.

The isolated source has one public report. The candidate in the original namespace retains all 26 public reports. Both are uncompiled.
