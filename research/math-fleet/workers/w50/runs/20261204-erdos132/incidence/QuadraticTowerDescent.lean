import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Erdos132.QuadraticTowerDescent
noncomputable section

private def represented (K : Subfield ℝ) (s z : ℝ) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, z = a + b*s

private theorem inverse_representation (K : Subfield ℝ) (s : ℝ) (sq : s^2∈K)
    {a b : ℝ} (ha : a∈K) (hb : b∈K) : represented K s (a+b*s)⁻¹ := by
  by_cases hs : s ∈ K
  · exact ⟨_, K.inv_mem (K.add_mem ha (K.mul_mem hb hs)), 0, K.zero_mem, by ring⟩
  by_cases hz : a+b*s = 0
  · exact ⟨0,K.zero_mem,0,K.zero_mem,by rw [hz]; simp⟩
  have conjugate : a-b*s ≠ 0 := by
    intro he
    have bs : b ≠ 0 := by
      intro h
      rw [h, zero_mul, sub_zero] at he
      exact hz (by rw [he,h]; ring)
    have heq : a / b = s := (div_eq_iff bs).mpr (by linarith only [he])
    exact hs (heq ▸ K.div_mem ha hb)
  let den := a^2-b^2*s^2
  have hd : den = (a+b*s)*(a-b*s) := by dsimp only [den]; ring
  have nz : den ≠ 0 := by rw [hd]; exact mul_ne_zero hz conjugate
  have inside : den∈K := K.sub_mem (K.pow_mem ha 2) (K.mul_mem (K.pow_mem hb 2) sq)
  refine ⟨a/den,K.div_mem ha inside,-b/den,K.div_mem (K.neg_mem hb) inside,?_⟩
  field_simp [nz,hz]
  dsimp only [den]
  ring

private def spanField (K : Subfield ℝ) (s : ℝ) (sq : s^2∈K) : Subfield ℝ where
  carrier := {z | represented K s z}
  zero_mem' := ⟨0,K.zero_mem,0,K.zero_mem,by ring⟩
  one_mem' := ⟨1,K.one_mem,0,K.zero_mem,by ring⟩
  neg_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact ⟨-a,K.neg_mem ha,-b,K.neg_mem hb,by ring⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a+c,K.add_mem ha hc,b+d,K.add_mem hb hd,by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,d,hd,rfl⟩
    exact ⟨a*c+(b*d)*s^2,K.add_mem (K.mul_mem ha hc) (K.mul_mem (K.mul_mem hb hd) sq),
      a*d+b*c,K.add_mem (K.mul_mem ha hd) (K.mul_mem hb hc),by ring⟩
  inv_mem' := by
    rintro _ ⟨a,ha,b,hb,rfl⟩
    exact inverse_representation K s sq ha hb

def adjoinRoot (K : Subfield ℝ) (s : ℝ) : Subfield ℝ :=
  Subfield.closure (insert s (K : Set ℝ))

theorem base_le (K : Subfield ℝ) (s : ℝ) : K ≤ adjoinRoot K s :=
  fun _ hz => Subfield.subset_closure (Set.mem_insert_of_mem _ hz)

theorem root_mem (K : Subfield ℝ) (s : ℝ) : s ∈ adjoinRoot K s :=
  Subfield.subset_closure (Set.mem_insert _ _)

private theorem normalForm (K : Subfield ℝ) {s x : ℝ} (sq : s^2∈K)
    (hx : x∈adjoinRoot K s) : represented K s x := by
  have cover : adjoinRoot K s ≤ spanField K s sq := by
    apply Subfield.closure_le.mpr
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | h
    · exact ⟨0,K.zero_mem,1,K.one_mem,by ring⟩
    · exact ⟨z,h,0,K.zero_mem,by ring⟩
  exact cover hx

/-- A square returning to the old field has either its root or a root divided
by the new generator in the old field. Trivial adjunctions are included. -/
theorem square_descent (K : Subfield ℝ) {s x : ℝ} (ss : s^2∈K) (xs : x^2∈K)
    (hx : x∈adjoinRoot K s) : x∈K ∨ ∃ y∈K, x=y*s := by
  obtain ⟨a,ha,b,hb,eq⟩ := normalForm K ss hx
  by_cases az : a=0
  · exact Or.inr ⟨b,hb,by simpa [az] using eq⟩
  by_cases bz : b=0
  · left
    rw [eq,bz,zero_mul,add_zero]
    exact ha
  have mixed : (2*a*b)*s ∈ K := by
    have mem := K.sub_mem (K.sub_mem xs (K.pow_mem ha 2)) (K.mul_mem (K.pow_mem hb 2) ss)
    convert mem using 1 <;> rw [eq] <;> ring
  have den : 2*a*b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) az) bz
  have coef : 2*a*b ∈ K := K.mul_mem (K.mul_mem (K.natCast_mem 2) ha) hb
  have ratio : (2*a*b)*s/(2*a*b) = s := by field_simp [den]
  have ins : s∈K := ratio ▸ K.div_mem mixed coef
  exact Or.inl (eq.symm ▸ K.add_mem ha (K.mul_mem hb ins))

end
end Erdos132.QuadraticTowerDescent
#print axioms Erdos132.QuadraticTowerDescent.base_le
#print axioms Erdos132.QuadraticTowerDescent.root_mem
#print axioms Erdos132.QuadraticTowerDescent.square_descent
