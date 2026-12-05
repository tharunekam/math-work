import Mathlib

/-!
Sadowski's five-input family, as reported by A. Dujella in
"Open problems on Diophantine m-tuples and elliptic curves", Problem 1.5.
The existence of a sixth input is the registered MO511399 question.
-/
namespace MO511399.Sadowski

def value (t x : ℕ) : ℕ := (x+1)*((12*t+7)*x+1)*((12*t^2+19*t+8)*x+1)

private theorem fromInt (n : ℕ) (r : ℤ) (h : (n:ℤ)=r^2) : IsSquare n := by
  refine ⟨r.natAbs, ?_⟩
  simpa [pow_two,Int.natAbs_mul] using congrArg Int.natAbs h

private theorem integerRoots (k l : ℤ) (h : l^2+l=33*k^2+23*k+4) :
    (21*k+5-3*l+1)*((24*k+7)*(21*k+5-3*l)+1)*((48*k^2+38*k+8)*(21*k+5-3*l)+1) =
      (3888*k^3-720*k^2*l+3726*k^2-498*k*l+1209*k-87*l+132)^2 ∧
    (21*k+8+3*l+1)*((24*k+7)*(21*k+8+3*l)+1)*((48*k^2+38*k+8)*(21*k+8+3*l)+1) =
      (3888*k^3+720*k^2*l+4446*k^2+498*k*l+1707*k+87*l+219)^2 := by
  constructor
  · linear_combination (18*(24*k + 7)*(312*k^3 - 72*k^2*l + 343*k^2 - 57*k*l + 132*k - 12*l + 17)) * h
  · linear_combination (18*(24*k + 7)*(312*k^3 + 72*k^2*l + 415*k^2 + 57*k*l + 189*k + 12*l + 29)) * h

private theorem parameters (B : ℕ) :
    ∃ k l : ℕ, B ≤ k ∧ 2 ≤ k ∧ 5*k+3 ≤ l ∧ l ≤ 6*k+1 ∧ l^2+l=33*k^2+23*k+4 := by
  induction B with
  | zero => exact ⟨2,13,by decide,by decide,by decide,by decide,by decide⟩
  | succ B ih =>
    obtain ⟨k,l,hB,hk,hlo,hhi,h⟩ := ih
    refine ⟨1057*k+184*l+460,6072*k+1057*l+2644,by omega,by omega,by omega,by omega,?_⟩
    linear_combination h

set_option maxHeartbeats 600000 in
/-- Arbitrarily large distinct coefficient triples in Sadowski's family have five positive inputs. -/
theorem unbounded_five (B : ℕ) :
    ∃ t : ℕ, B ≤ t ∧ 1 < 12*t+7 ∧ 12*t+7 < 12*t^2+19*t+8 ∧
      ∃ x : Fin 5 → ℕ, Function.Injective x ∧ ∀ i, 0 < x i ∧ IsSquare (value t (x i)) := by
  obtain ⟨k,l,hB,hk,hlo,hhi,h⟩ := parameters B
  let t := 2*k
  let m := 21*k+5-3*l
  let p := 21*k+8+3*l
  let z := (16*t^2+20*t+5)*(144*t^3+276*t^2+157*t+24)
  have sub_ok : 3*l ≤ 21*k+5 := by omega
  have hZ : (l:ℤ)^2+l=33*(k:ℤ)^2+23*k+4 := by exact_mod_cast h
  obtain ⟨hm,hp⟩ := integerRoots (k:ℤ) (l:ℤ) hZ
  have sm : IsSquare (value t m) := by
    apply fromInt _ (3888*(k:ℤ)^3-720*(k:ℤ)^2*l+3726*(k:ℤ)^2-498*(k:ℤ)*l+1209*k-87*l+132)
    convert hm using 1
    simp [value,t,m,Nat.cast_sub sub_ok]
    ring
  have sp : IsSquare (value t p) := by
    apply fromInt _ (3888*(k:ℤ)^3+720*(k:ℤ)^2*l+4446*(k:ℤ)^2+498*(k:ℤ)*l+1707*k+87*l+219)
    convert hp using 1
    simp [value,t,p]
    ring
  have st : IsSquare (value t t) := ⟨(t+1)*(3*t+1)*(4*t+1), by unfold value; ring⟩
  have sq : IsSquare (value t (4*t+1)) :=
    ⟨4*(2*t+1)*(3*t+1)*(4*t+3), by unfold value; ring⟩
  have sz : IsSquare (value t z) :=
    ⟨(t+1)*(3*t+1)*(4*t+1)*(48*t^2+52*t+11)*(48*t^2+76*t+29)*(48*t^2+76*t+31),
      by dsimp [value,z]; ring⟩
  have h₀ : 0 < t := by dsimp [t]; omega
  have h₁ : t < m := by dsimp [t,m]; omega
  have h₂ : m < 4*t+1 := by dsimp [t,m]; omega
  have h₃ : 4*t+1 < p := by dsimp [t,p]; omega
  have h₄ : p < z := by dsimp [p,z,t]; ring_nf; omega
  let x : Fin 5 → ℕ := ![t,m,4*t+1,p,z]
  refine ⟨t,by dsimp [t]; omega,by omega,by omega,x,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [x] at hij ⊢ <;> first | rfl | omega
  · intro i
    fin_cases i
    · exact ⟨h₀,st⟩
    · exact ⟨by change 0 < m; omega,sm⟩
    · exact ⟨by change 0 < 4*t+1; omega,sq⟩
    · exact ⟨by change 0 < p; omega,sp⟩
    · exact ⟨by change 0 < z; omega,sz⟩


/-- The five-input lower bound in the exact finite-product and cardinality conventions
of the registered question. -/
theorem registered_lower_bound :
    ∃ a : Fin 3 → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
      5 ≤ {x : ℕ | 0 < x ∧ IsSquare (∏ i, (a i * x + 1))}.encard := by
  obtain ⟨t,_,h₁,h₂,x,hx,hs⟩ := unbounded_five 0
  let a : Fin 3 → ℕ := ![1,12*t+7,12*t^2+19*t+8]
  refine ⟨a,?_,?_,?_⟩
  · intro i j he
    fin_cases i <;> fin_cases j <;> dsimp [a] at he ⊢ <;> first | rfl | omega
  · intro i
    fin_cases i <;> dsimp [a] <;> omega
  · have sub : Set.range x ⊆ {n : ℕ | 0 < n ∧ IsSquare (∏ i, (a i * n + 1))} := by
      rintro n ⟨i,rfl⟩
      obtain ⟨pos,sq⟩ := hs i
      refine ⟨pos,?_⟩
      simpa [a,value,Fin.prod_univ_succ,Nat.mul_assoc] using sq
    simpa using hx.encard_range.trans (Set.encard_le_encard sub)

end MO511399.Sadowski

#print axioms MO511399.Sadowski.unbounded_five

#print axioms MO511399.Sadowski.registered_lower_bound
