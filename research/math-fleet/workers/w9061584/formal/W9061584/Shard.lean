import W9061584.Evaluator

namespace W9061584.Search

abbrev Continuation := ℕ → ℕ → ℕ → List ℕ → Bool
abbrev Marked := ℕ → Continuation

/-- One ordinary verifier layer, with its recursive calls exposed. -/
def layer (m a s i : ℕ) (ds : List ℕ) (cont : Continuation) : Bool :=
    if limit≤a ∨ 2*a ≤ s then true else
    let g := Nat.gcd s (2*a)
    let ds := ds.filter fun δ => δ%g==0 && !covered a δ
    if ds.isEmpty then true else
    let top := (limit-1)/a
    let modl := s/g
    if m>0 && top/modl≤16 then crtCheck a s g (m+1) (primeAt i) top modl ds
    else if m=0 then false
    else primeScan (fun aa ss j => cont aa ss j ds) a s m primes.size i

/-- Each marked descendant is proved separately. The initial call itself is always checked. -/
def sharded (marked : Marked) : ℕ → Continuation
  | 0, _, _, _, _ => false
  | m+1, a, s, i, ds =>
    layer m a s i ds fun aa ss j dd =>
      marked m aa ss j dd || sharded marked m aa ss j dd

theorem sharded_eq (marked : Marked)
    (hknown : ∀ m a s i ds, marked m a s i ds = true →
      sharded marked m a s i ds = true)
    (m : ℕ) : ∀ a s i ds, sharded marked m a s i ds = verify m a s i ds := by
  induction m with
  | zero => intros; rfl
  | succ m ih =>
    have hf : (fun a s i ds => marked m a s i ds || sharded marked m a s i ds) = verify m := by
      funext a s i ds
      cases hm : marked m a s i ds with
      | false => simpa [hm] using ih a s i ds
      | true => simp [hm, ← ih a s i ds, hknown m a s i ds hm]
    intro a s i ds
    change layer m a s i ds _ = layer m a s i ds (verify m)
    rw [hf]

end W9061584.Search
