import PatternReduction
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases

namespace A154258.SeparatedProgressions
open A154258.ShiftDifference A154258.CommonPattern

def Off (u : ℕ) : Prop := ∃ s t, Eligible s t ∧ shift s t=u

def AxisFree (d : ℕ) : Prop :=
  (∀ i j : ℕ, Nat.fib i+d≠Nat.fib j) ∧
  (∀ i j : ℕ, 2≤i → 2≤j → (Nat.fib i)^2+d≠(Nat.fib j)^2)

def Witness (n p : ℕ) : Prop := p.Prime ∧ Odd p ∧ ∃ u, Off u ∧ p+u=n

/-- A shared deficit across any off-axis gap has an effective finite representation. -/
theorem both_bounded {d K u : ℕ} (hK : 6≤K) (hB : d<Nat.fib (K-3))
    (clean : AxisFree d) (a : Off u) (b : Off (u+d)) :
    (∃ i j : ℕ, Eligible i j ∧ i≤2*K ∧ j≤K ∧ shift i j=u) ∧
    (∃ i j : ℕ, Eligible i j ∧ i≤2*K ∧ j≤K ∧ shift i j=u+d) := by
  classical
  let gap (k : Fin 2) := if k=0 then 0 else d
  have rows (k : Fin 2) : Off (u+gap k) := by fin_cases k <;> simp [gap,a,b]
  choose s t ok eq using (show ∀ k : Fin 2, ∃ i j, Eligible i j ∧ shift i j=u+gap k from rows)
  obtain ⟨r,_,rm⟩ := Finset.exists_max_image Finset.univ s Finset.univ_nonempty
  obtain ⟨c,_,cm⟩ := Finset.exists_max_image Finset.univ t Finset.univ_nonempty
  have v (k : Fin 2) : value s t k=u+gap k := eq k
  have close (j k : Fin 2) : value s t j ≤ value s t k + d := by
    rw [v j,v k]
    by_cases z : j=0
    · simp only [gap,z,if_true]; omega
    · simp only [gap,z,if_false]; omega
  have shapes := joint_reduction s t r c K d hK hB
    (fun k => (ok k).1) (fun k => (ok k).2.1)
    (fun k => rm k (Finset.mem_univ k)) (fun k => cm k (Finset.mem_univ k)) close
  have first : value s t 0=u := v 0
  have second : value s t 1=u+d := v 1
  rcases shapes with ⟨w,f⟩ | ⟨w,f⟩ | rect
  · have any (k : Fin 2) : ∃ i, value s t k=w+Nat.fib i := by
      rcases f k with zero | ⟨i,_,fi⟩
      · exact ⟨0,by simpa only [Nat.fib_zero,Nat.add_zero] using zero⟩
      · exact ⟨i,fi⟩
    obtain ⟨i,fi⟩ := any 0
    obtain ⟨j,fj⟩ := any 1
    exact False.elim (clean.1 i j (by omega : Nat.fib i+d=Nat.fib j))
  · obtain ⟨i,si,fi⟩ := f 0
    obtain ⟨j,sj,fj⟩ := f 1
    exact False.elim (clean.2 i j si sj (by omega : (Nat.fib i)^2+d=(Nat.fib j)^2))
  · exact ⟨⟨s 0,t 0,ok 0,(rect 0).1,(rect 0).2,first⟩,
      ⟨s 1,t 1,ok 1,(rect 1).1,(rect 1).2,second⟩⟩

/-- A shared deficit across any off-axis gap has an effective finite representation. -/
theorem shared_bounded {d K u : ℕ} (hK : 6≤K) (hB : d<Nat.fib (K-3))
    (clean : AxisFree d) (a : Off u) (b : Off (u+d)) :
    ∃ i j : ℕ, Eligible i j ∧ i≤2*K ∧ j≤K ∧ shift i j=u := by
  exact (both_bounded hK hB clean a b).1

/-- Any shared prime is a translate from the rectangle of bounded original indices. -/
theorem prime_in_finite_menu {n p d K : ℕ} (hK : 6≤K) (hB : d<Nat.fib (K-3))
    (clean : AxisFree d) (a : Witness n p) (b : Witness (n+d) p) :
    ∃ i j : ℕ, Eligible i j ∧ i≤2*K ∧ j≤K ∧ p+shift i j=n := by
  obtain ⟨_,_,u,hu,eu⟩ := a
  obtain ⟨_,_,v,hv,ev⟩ := b
  have h : v=u+d := by omega
  obtain ⟨i,j,ok,hi,hj,eq⟩ := shared_bounded hK hB clean hu (h ▸ hv)
  exact ⟨i,j,ok,hi,hj,by omega⟩

/-- A progression using only off-axis gaps cannot share a prime outside its finite menu. -/
theorem progression_pair {D L K n p i j : ℕ} (hK : 6≤K)
    (range : L*D<Nat.fib (K-3))
    (clean : ∀ t : ℕ, 0<t → t≤L → AxisFree (t*D))
    (ij : i<j) (span : j-i≤L) (a : Witness (n+i*D) p) (b : Witness (n+j*D) p) :
    ∃ s t : ℕ, Eligible s t ∧ s≤2*K ∧ t≤K ∧ p+shift s t=n+i*D := by
  have diff : 0<j-i := by omega
  have eq : n+i*D+(j-i)*D=n+j*D := by
    have add : i+(j-i)=j := by omega
    rw [Nat.add_assoc,← Nat.add_mul,add]
  exact prime_in_finite_menu hK (lt_of_le_of_lt (Nat.mul_le_mul_right D span) range)
    (clean (j-i) diff span) a (eq.symm ▸ b)

#print axioms shared_bounded
#print axioms prime_in_finite_menu
#print axioms progression_pair
end A154258.SeparatedProgressions
