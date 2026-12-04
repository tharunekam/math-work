# Independent review of the residue 17 modulo 29

**PASS.** For every natural shift \(k\equiv17\pmod{29}\) and every
natural divisor \(d\mid k\), Lean proves
\(4\tau(29d)\le k+2\). This bounds the divisor count of the specified
baseline \(29d\). The theorem therefore rules out a strict margin of
\(4\tau(29d)>k+2\) or \(3\tau(29d)>k+2\) anywhere in this residue
class. The endpoint itself, other factors of \(n-k\), larger baseline
divisors, multi-prime branches, and existence of a witness are outside
its quantifiers. The residue condition applies to a shift when deriving
\(29\mid n-k\) from an endpoint with the same residue.

The cutoff lemma covers both parts of each divisor pair. If a divisor
\(x>B\) and its positive complement \(m/x>B\), then
\(m\ge(B+1)^2\), contradicting the strict hypothesis. All divisors thus
belong to a union of two sets of cardinality at most \(B\). Overlap and
square divisors preserve this upper bound. The assumptions \(m>0\) and
\(m<(B+1)^2\) make \(B=0\) vacuous.

For \(k\ge256\), write \(B=\lfloor k/16\rfloor\). Then \(B\ge16\)
and \(k<16(B+1)\le(B+1)^2\). Hence
\(8\tau(k)\le16B\le k\), including \(k=256\). The nine smaller
shifts are exactly \(17,46,75,104,133,162,191,220,249\).
Independent divisor enumeration gives counts
\(2,4,6,8,4,10,2,12,4\) in that order. Each satisfies
\(8\tau(k)\le k+2\), precisely the weak inequality used downstream.

Finally \(29\nmid k\) implies \(29\nmid d\). Primality of 29 gives
\(\tau(29d)=2\tau(d)\), and \(d\mid k\) gives
\(\tau(d)\le\tau(k)\). The congruence guarantees \(k>0\), so a zero
divisor or zero predecessor never enters this inference.

I recomputed the source and receipt hashes, matched both raw output
logs, and checked all four printed axiom reports against `propext`,
`Classical.choice`, and `Quot.sound`. The source contains no placeholder,
custom axiom, or native decision procedure. The receipt records exit
zero under strict Lean 4.33.1 and the pinned Formal Conjectures and
Mathlib commits. This independent review uses the recorded compilation.

| Artifact | SHA256 |
| --- | --- |
| [Lean source](Mod29BranchLimit.lean) | `2c11b15b35a0fa81a3210503f8e1e2270edfbca0c5400dfbf90f7dceca3d6206` |
| [Checker receipt](Mod29BranchLimit.receipt.json) | `df57b71c3706eaf57b0d62a5c05ce933724207fd10636d5c040f34b79ea893cb` |
