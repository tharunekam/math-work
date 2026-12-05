module

prelude
public import DyadicWitnesses
public import FiniteAvoidance
import Init.RCases

@[expose] public section
namespace A154258.Multiplicity.Core

private theorem four_mul_pow (e : Nat) : 4*2^e = 2^(e+2) := by
  rw [Nat.pow_add]
  exact Nat.mul_comm 4 (2^e)

/-- The large fiber has logarithmic size even after an arbitrary finite
exclusion. All three coordinates in every representation can be made large. -/
theorem quantitative_avoidance (f : Nat → Nat) (hf : FibonacciLaws f)
    (P : Nat → Prop)
    (supply : ∀ m : Nat, 2 ≤ m → ∃ ps : List Nat, ps.Nodup ∧ 0 < ps.length ∧
      (∀ p ∈ ps, P p ∧ p ≤ 2^m) ∧ 2^m ≤ 5*m*ps.length)
    (K B : Nat) (forbidden : List Nat) :
    ∃ n : Nat, 300 < n ∧ B < n ∧ ∃ ys : List Triple,
      K < ys.length ∧ n.log2 < 3700*ys.length ∧ (ys.map Prod.fst).Nodup ∧ ∀ w ∈ ys,
        P w.1 ∧ B < w.1 ∧ w.1 ∉ forbidden ∧ B < w.2.1 ∧ B < w.2.2 ∧
        1 < w.2.1 ∧ 1 < w.2.2 ∧ f w.2.1 % 2 = 1 ∧ sumAt f w = n := by
  let bad := List.range (B+1) ++ forbidden
  let R := B+K+forbidden.length+302
  let J := R+bad.length
  let N := R+200*(J+1)+1
  let m := 9*N+2
  have hb : bad.length = B+1+forbidden.length := by simp [bad]
  have hbR : bad.length ≤ R := by dsimp [R]; omega
  have hKR : K < R := by dsimp [R]; omega
  have hBR : B < R := by dsimp [R]; omega
  have hR : 301 ≤ R := by dsimp [R]; omega
  obtain ⟨ps,hpu,hpp,hprops,hcount⟩ := supply m (by dsimp [m]; omega)
  obtain ⟨n,hn,hup,xs,hsize,huniq,hrep⟩ := dyadic_witnesses_bounded f hf R J N
    (by dsimp [N]; omega) (by dsimp [N]; omega) ps hpu hpp
    (fun p hp => (hprops p hp).2) hcount
  obtain ⟨ys,hyl,huy,hys⟩ := avoid_finitely_many Prod.fst bad xs R huniq hsize
  have hm : m+2 ≤ 3700*ys.length := by dsimp only [m,N,J]; omega
  have hlog : n < 2^(3700*ys.length) := by
    calc
      n ≤ 3*2^m := hup
      _ < 4*2^m := Nat.mul_lt_mul_of_pos_right (by decide) (Nat.pow_pos (by decide))
      _ = 2^(m+2) := four_mul_pow m
      _ ≤ 2^(3700*ys.length) := Nat.pow_le_pow_right (by decide) hm
  refine ⟨n,by omega,by omega,ys,by omega,(Nat.log2_lt (by omega)).mpr hlog,huy,?_⟩
  intro w hw
  obtain ⟨hx,havoid⟩ := hys w hw
  obtain ⟨hprime,hs,ht,hs1,ht1,hodd,he⟩ := hrep w hx
  have hlarge : B < w.1 := by
    apply Nat.lt_of_not_ge
    intro h
    exact havoid (List.mem_append_left _ (List.mem_range.mpr (by omega)))
  exact ⟨(hprops _ hprime).1,hlarge,fun h => havoid (List.mem_append_right _ h),
    by omega,by omega,hs1,ht1,hodd,he⟩

end A154258.Multiplicity.Core

#print axioms A154258.Multiplicity.Core.quantitative_avoidance
