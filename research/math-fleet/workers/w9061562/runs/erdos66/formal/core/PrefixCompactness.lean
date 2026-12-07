import Init

namespace Erdos66.Prefix

def Unbounded (p : Nat → Prop) : Prop := ∀ b, ∃ n, b ≤ n ∧ p n

structure Layer where
  member : Nat → Prop
  unbounded : Unbounded member

noncomputable def selectedBit (p : Nat → Prop) (color : Nat → Bool) : Bool := by
  classical
  exact if Unbounded (fun n => p n ∧ color n = true) then true else false

theorem selected_unbounded (p : Nat → Prop) (hp : Unbounded p) (color : Nat → Bool) :
    Unbounded (fun n => p n ∧ color n = selectedBit p color) := by
  classical
  unfold selectedBit
  split
  next ht => exact ht
  next ht =>
    obtain ⟨k, hk⟩ := Classical.not_forall.mp ht
    intro b
    obtain ⟨n, hn, hpn⟩ := hp (max k b)
    have hkn : k ≤ n := Nat.le_trans (Nat.le_max_left k b) hn
    have hbn : b ≤ n := Nat.le_trans (Nat.le_max_right k b) hn
    cases hc : color n with
    | false => exact ⟨n, hbn, hpn, hc⟩
    | true => exact False.elim (hk ⟨n, hkn, hpn, hc⟩)

noncomputable def child (f : Nat → Nat → Bool) (k : Nat) (s : Layer) : Layer where
  member n := s.member n ∧ f n k = selectedBit s.member (fun m => f m k)
  unbounded := selected_unbounded s.member s.unbounded (fun m => f m k)

noncomputable def layers (f : Nat → Nat → Bool) : Nat → Layer
  | 0 => ⟨fun _ => True, fun b => ⟨b, Nat.le_refl b, True.intro⟩⟩
  | k+1 => child f k (layers f k)

noncomputable def path (f : Nat → Nat → Bool) (k : Nat) : Bool :=
  selectedBit (layers f k).member (fun m => f m k)

theorem restrict {f : Nat → Nat → Bool} {i j : Nat} (h : i ≤ j) (m : Nat) :
    (layers f j).member m → (layers f i).member m := by
  induction h with
  | refl => exact id
  | step h ih => exact fun hm => ih hm.1

/-- Every finite horizon may use a different witness. The predicates at n
must depend only on membership at positions 0 through n. -/
theorem finite_to_infinite (P : Nat → (Nat → Bool) → Prop)
    (hlocal : ∀ n f g, (∀ i, i ≤ n → f i = g i) → P n f → P n g)
    (hfinite : ∀ m, ∃ f, ∀ n, n ≤ m → P n f) : ∃ f, ∀ n, P n f := by
  classical
  let f := fun m => Classical.choose (hfinite m)
  refine ⟨path f, ?_⟩
  intro n
  obtain ⟨m, hnm, hm⟩ := (layers f (n+1)).unbounded n
  apply hlocal n (f m) (path f) ?_ (Classical.choose_spec (hfinite m) n hnm)
  intro i hi
  have hsmall := restrict (f := f) (Nat.succ_le_succ hi) m hm
  exact hsmall.2

end Erdos66.Prefix

#print axioms Erdos66.Prefix.finite_to_infinite
