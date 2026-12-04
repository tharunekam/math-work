# Inverse markers and actual-age trace witnesses

## Existing source

This is an application of existing sponsor results, not a priority claim.
At Rule30PrizeKit commit 9cf48d591785a51168f591c763de379ae7bb22b6,
`equivalents/Rule30Equivalents/Preimages.lean` (Git blob
f6830215f6c846251187be41397a491a09fa4a90) proves
`eq_true_of_window` and `eq_of_evol_one_eq_on_of_window`.
The exact source statements/proofs are in `inverse-marker-excerpt.lean.txt`.
Source URL:
https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/equivalents/Rule30Equivalents/Preimages.lean

An image word 010 at positions q,q+1,q+2 forces the preimage bit q-1
to be black. If two images agree from p+1 through q+2 with p<q and
contain this marker, their preimages agree at p. This is a statement
about actual one-step images; it does not authorize replacing positive-age
seed rows by arbitrary negative-time inverse histories.

The finite check first considered here used 00100 to fix two predecessor
bits. That is already a consequence of the stronger published 010 lemma.
No new inverse identity or separate upstream submission is proposed.

## Application to the actual seed

Suppose actual rows at ages s+1 and t+1 give a trace witness: the two
shifted center traces agree for h<d and differ at h=d. If both rows have
010 at positions1,2,3, then their actual predecessor center bits are both
black. The shifted center traces beginning at actual ages s and t
therefore first differ at d+1. All ages remain natural.

More generally, agreement on a sufficiently long positive spatial prefix
and a common 010 marker can force the preceding center bits to agree,
without requiring the full symmetric predecessor window to match. This
can lift a known witness once. It supplies no unbounded actual family.

## Exact limitation of iterating one common finite window

If the known common image interval ends at position B, a usable 010
marker beginning at q must satisfy q+2<=B. The source inverse lemma
then guarantees predecessor agreement only through q-1. Thus the
right endpoint guaranteed by this particular certificate decreases by
at least3 at each inverse step.

After r such steps the guaranteed endpoint is at most B-3r. To continue
certifying the center from that propagated interval requires B>=3r.
The argument can amplify a known finite witness by a finite amount; it
cannot produce arbitrarily many predecessor agreements from a single
fixed common window. Extra independently established coincidences in
the actual orbit would be needed to replenish the interval.

Repeated use of the fixed marker at positions1,2,3 would instead force
a corresponding run of black center bits in the actual past. Arbitrarily
long such runs are not established here. Almost-everywhere or generic
invertibility does not supply them for the singleton seed.

The unresolved obligation is an unbounded actual-orbit supply of common
windows with suitable inverse-marker histories, or another uniform
witness construction. No Lean check or full-target proof is claimed.

