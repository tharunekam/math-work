import Tight139
import allLocal102

/-! Bind the sharp 139-cell band restrictions to the original progression conditions and the checked 102-cell theorem. -/

namespace Green17Tight139
open Green17Prefix204

private theorem count_filter (f : Nat → Bool) (s n : Nat) :
    count f s n=((List.range n).filter (fun j => f (s+j))).length := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append]
    cases bit : f (s+n) <;> simp [count,ih,bit]

private theorem witness_count (f : Nat → Bool) (s n : Nat) (xs : List Nat)
    (nd : xs.Nodup) (pts : ∀ j ∈ xs, j<n ∧ f (s+j)=true) : xs.length ≤ count f s n := by
  rw [count_filter]
  apply nd.length_le_of_subset
  intro j hj
  have h := pts j hj
  exact List.mem_filter.mpr ⟨List.mem_range.mpr h.1,h.2⟩

structure Original (f : Nat → Bool) : Prop where
  free : ∀ a d, 0<d → a+2*d<139 → f a=true → f (a+d)=true → f (a+2*d)=true → False
  hit : ∀ a d, 0<d → a+16*d<139 → ∃ t : Nat, t<17 ∧ f (a+t*d)=true

theorem of_original (f : Nat → Bool) (original : Original f) (cap : count f 0 139 ≤ 10) : Model f where
  cap := cap
  short s inside := by
    obtain ⟨j,hj,h⟩ := original.hit s 1 (by decide) (by omega)
    have pts : ∀ x ∈ [j], x<17 ∧ f (s+x)=true := by
      intro x hx
      simp only [List.mem_singleton] at hx
      subst x
      exact ⟨hj,by simpa using h⟩
    exact witness_count f s 17 [j] (by simp) pts
  long s inside := by
    let g := fun j => f (s+j)
    have free (a d : Nat) (dp : 0<d) (lim : a+2*d<102)
        (r0 : g a=true) (r1 : g (a+d)=true) (r2 : g (a+2*d)=true) : False := by
      apply original.free (s+a) d dp (by omega) r0
      · simpa only [g,Nat.add_assoc] using r1
      · simpa only [g,Nat.add_assoc] using r2
    have hit (a d : Nat) (dp : 0<d) (lim : a+16*d<102) :
        ∃ t : Nat,t<17 ∧ g (a+t*d)=true := by
      obtain ⟨t,ht,h⟩ := original.hit (s+a) d dp (by omega)
      exact ⟨t,ht,by simpa only [g,Nat.add_assoc] using h⟩
    obtain ⟨xs,size,nd,pts⟩ := Green17Lower102.eight_in_102 g free hit
    have c := witness_count f s 102 xs nd pts
    simpa only [size] using c

theorem sharp_geometry (f : Nat → Bool) (original : Original f) (cap : count f 0 139 ≤ 10) :
    (∀ s : Nat, s≤3 → count f s 17=1 ∧ count f (s+17) 17=1 ∧
        count f (s+102) 17=1 ∧ count f (s+119) 17=1) ∧
    (∀ b : Nat, b=0 ∨ b=17 ∨ b=34 ∨ b=102 ∨ b=119 ∨ b=136 →
      ∀ j : Nat, j<3 → f (b+j)=false) :=
  ⟨edge_bands f (of_original f original cap),forced_blue f (of_original f original cap)⟩

#print axioms of_original
#print axioms sharp_geometry
end Green17Tight139
