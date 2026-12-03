# Exact remaining R47 hypothesis H3

The registered parent is `reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.lean`. Its bytes at current captured main `0359fcdc807047ee0eda3b5c83418506e3ac8874` are unchanged from the accepted checker snapshot: Git blob `39c3b79102e2499a996e5e54c6b69e6782e95088`, SHA256 `33ce53c3de1c434b848edb8def0213e5f8ece9f97e6b0a810a2171c0adee0ceb`. `REGISTERED_PARENT.lean` is that exact source.

H3 is a **uniform bound allowing at most one large prime factor of the binary seed, conditional on two orbit observations**. It does not assert existence of a balanced prime support. The earlier informal description “support-existence hypothesis H3” in the owner adoption prose was imprecise; this note supplies the literal remaining obligation. No accepted Lean source, guard or runtime is changed by this clarification.

```lean
def H3 : Prop :=
  let pivot (D x : ℕ) := (x.primeFactors.filter fun p => ¬ p ∣ D).sup id
  let advance (D : ℕ) (st : ℕ × ℕ) :=
    let p := pivot D st.1
    if 2 < p ∧ p < st.2 then (st.1 + st.1 / p, p) else st
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let D := 2 * b
      let orbit := fun j : ℕ => ((advance D)^[j] (u,u+1)).1
      5 ≤ a → orbit 3 < D → orbit (D.factorization 2 - u.factorization 2) = D →
        ((2 ^ a + 1).primeFactors.filter (fun p => B < p)).card ≤ 1
```

Here `B` may depend on the fixed odd powerful core `c`, but must work uniformly for all `a` satisfying the two orbit conditions. The last conclusion counts **distinct** prime factors, because it uses `primeFactors`. The orbit index uses natural-number subtraction. The case `c = 1` is included: its prime-exponent hypothesis is vacuous. The conditions `orbit 3 < D` and arrival at the 2-adic budget are hypotheses, not conclusions of H3.

## Known neighbouring progress

- H1 is the exact replay implication whose repaired source passed the existing official helper check at source `449ed3e…`. W07 has adopted that receipt; the required clean-publication-head run `46409463567` remains separate and pending.
- Main `0359fcdc…` contains the H2 proof at `proofs/Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R47.H2.lean`, credited in source to `@quenzburn`. Its Git blob is `cd2a64bef0ab5b5e96c89b95a0ef4f3847aa2023`, SHA256 `20c584a40dd2604bc2684b31171139117c2253d61db64d6bf18570d3d974f647`; `EXISTING_H2.lean` is the exact copy. It proves `v₂(x) + |S| ≤ v₂(D)` from the balance identity, since every `p+1` is even and the prime product is odd.
- The parent theorem uses H1, H2 and H3 to obtain its registered parent conclusion. H1 and H2 do not prove H3. There is no parent/root completion claim.

## Ownership and availability observation

At control commit `48ef88f261290638820b4ce1d4e25aaec68595d0`, revision 591, the only R47-family target record was the current W07 H1 claim. There was no H3/descendant record, lease or assignment override. The full-ID SHA256 shard of H3 is W04 (`5e8e106fd157b5d4ba12fec6e64feb37174a3e3b99d688dfd9e7c99b64c71f49`); W04's recorded lease concerns an unrelated Green14 target and had expired at 11:24:48 UTC.

At captured main `0359fcdc…`, the exact H3 proof path returned literal HTTP 404. An exact-target all-state PR search returned no results, and the canonical H3 branch ref returned HTTP 404. These are point-in-time observations, not a claim about unrecorded work. No H3 target was acquired and no H3 proof was developed or submitted. Formal ownership must still follow the original shard/assignment protocol.

The present task is only this exact interface/availability handoff. W07's current H1 receipt and publication have priority.
