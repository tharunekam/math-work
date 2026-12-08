import Mathlib

namespace E138Regularity.Higher

private theorem support_of_cast_equality {r K : ℕ} {y : ℤ} (eq : (r : ℤ) = y) :
    (r < K ↔ 0 ≤ y ∧ y < (K : ℤ)) ∧ (r < K → (r : ℤ) = y) := by
  subst y
  constructor
  · constructor
    · intro h
      exact ⟨by positivity, by exact_mod_cast h⟩
    · intro h
      exact_mod_cast h.2
  · exact fun _ => rfl

/-- A cyclic progression whose full drift is no larger than the gap
outside [0,K) has a single ordinary lift on *all* its supported sites.
This chooses the lift once for the whole progression, including zeros. -/
theorem single_lift_on_original_support {p K L q:ℕ} (a:Fin p)
    (span:∀ j:Fin L,j.val*q+K≤p) :
    ∃ s:ℤ,(s=(a.val:ℤ) ∨ s=(a.val:ℤ)-(p:ℤ)) ∧
      ∀ j:Fin L,
        let y:=s+(j.val:ℤ)*(q:ℤ);
        let r:=(a.val+j.val*q)%p;
        (r<K ↔ 0≤y ∧ y<(K:ℤ)) ∧ (r<K → (r:ℤ)=y) := by
  have ap:=a.isLt
  by_cases crosses:∃ j:Fin L,p≤a.val+j.val*q
  · obtain ⟨j₀,witness⟩:=crosses
    have initial:K≤a.val:=by have h:=span j₀;omega
    refine ⟨(a.val:ℤ)-(p:ℤ),Or.inr rfl,?_⟩
    intro j
    dsimp only
    let x:=a.val+j.val*q
    have short:x<2*p:=by have h:=span j;dsimp [x];omega
    have xx:(x:ℤ)=(a.val:ℤ)+(j.val:ℤ)*(q:ℤ):=by simp [x]
    by_cases high:p≤x
    · have rem:x%p=x-p:=by
        rw [Nat.mod_eq_sub_mod high,Nat.mod_eq_of_lt (by omega)]
      have zz:((x%p:ℕ):ℤ)=(x:ℤ)-(p:ℤ):=by rw [rem,Nat.cast_sub high]
      apply support_of_cast_equality (r := x%p)
      rw [zz, xx]
      ring
    · have rem:x%p=x:=Nat.mod_eq_of_lt (by omega)
      have above:K≤x:=by dsimp [x];omega
      change (x%p<K ↔ _) ∧ (x%p<K → _)
      constructor <;> omega
  · refine ⟨(a.val:ℤ),Or.inl rfl,?_⟩
    intro j
    dsimp only
    have below:a.val+j.val*q<p:=lt_of_not_ge (fun h=>crosses ⟨j,h⟩)
    rw [Nat.mod_eq_of_lt below]
    apply support_of_cast_equality
    simp only [Nat.cast_add, Nat.cast_mul]

/-- With the same lift choice, a new-host zero-extended signal is
literally the original signal restricted to one ordinary index interval. -/
theorem zero_extended_support_lift {p K L q:ℕ} (a:Fin p) (span:∀ j:Fin L,j.val*q+K≤p)
    (f:ℕ→ℂ) :
    ∃ s:ℤ,(s=(a.val:ℤ) ∨ s=(a.val:ℤ)-(p:ℤ)) ∧
      ∀ j:Fin L,
        let y:=s+(j.val:ℤ)*(q:ℤ);
        let r:=(a.val+j.val*q)%p;
        (if r<K then f r else 0)=(if 0≤y ∧ y<(K:ℤ) then f y.toNat else 0) := by
  obtain ⟨s,choices,lifted⟩:=single_lift_on_original_support a span
  refine ⟨s,choices,?_⟩
  intro j
  dsimp only
  obtain ⟨membership,same⟩:=lifted j
  by_cases h:(a.val+j.val*q)%p<K
  · rw [if_pos h,if_pos (membership.mp h),←same h,Int.toNat_natCast]
  · rw [if_neg h,if_neg (fun z=>h (membership.mpr z))]

end E138Regularity.Higher
