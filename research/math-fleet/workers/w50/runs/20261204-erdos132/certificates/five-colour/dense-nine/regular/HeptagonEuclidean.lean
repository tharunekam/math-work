import HeptagonOnePoint
import Mathlib.Data.Complex.Basic

namespace Erdos132.HeptagonAxis
open Finset ComplexConjugate

private theorem normSq_one_of_seventh {z : ℂ} (period : z^7=1) : Complex.normSq z=1 := by
  let u := Complex.normSq z
  have positive : 0≤u := Complex.normSq_nonneg _
  have ep : u^7=1 := by simpa [u] using congrArg Complex.normSq period
  have f : (u-1)*(u^6+u^5+u^4+u^3+u^2+u+1)=0 := by
    calc _ = u^7-1 := by ring
         _ = 0 := by rw [ep,sub_self]
  have pos : 0<u^6+u^5+u^4+u^3+u^2+u+1 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp f).resolve_right pos.ne')

theorem spoke_norm (p a : ℂ) (unit : Complex.normSq a=1) :
    spoke p (conj p) a = (Complex.normSq (p-a) : ℂ) := by
  have product : a*conj a=1 := by simpa [unit] using Complex.mul_conj a
  have nz : a≠0 := by intro zero; simp [zero] at product
  have inv : conj a=a⁻¹ := by
    apply mul_left_cancel₀ nz
    exact product.trans (mul_inv_cancel₀ nz).symm
  rw [← Complex.mul_conj,map_sub,inv]
  unfold spoke
  field_simp [nz] <;> ring

/-- A Euclidean regular heptagon and a point together determine at least six
distinct squared distances unless the point is the centre or a vertex. -/
theorem physical_one_point {z p : ℂ} (period : z^7=1)
    (distinct : Function.Injective (fun i : Fin 7 => z^i.val))
    (S : Finset ℝ) (small : S.card≤5)
    (inner : ∀ j : Fin 3, Complex.normSq (1-z^(j.val+1)) ∈ S)
    (outer : ∀ i : Fin 7, Complex.normSq (p-z^i.val) ∈ S) :
    p=0 ∨ ∃ i : Fin 7, p=z^i.val := by
  classical
  by_cases zero : p=0
  · exact Or.inl zero
  right
  apply single_point (x:=p) (y:=conj p) period distinct zero
  let t := z+z⁻¹
  have unit := normSq_one_of_seventh period
  have units (n : ℕ) : Complex.normSq (z^n)=1 := by simp [unit]
  have nz : z≠0 := by intro eq; simp [eq] at period
  have notOne : z≠1 := by
    intro eq
    exact (by decide : (0:Fin 7)≠1) (distinct (by simp [eq]))
  have trace : z*t=z^2+1 := by dsimp [t]; field_simp [nz]; ring
  have cubic := trace_seven z t period notOne trace
  let T := S.image (fun b : ℝ => (b:ℂ))
  apply (card_le_card (t:=T) ?_).trans (card_image_le.trans small)
  intro c hc
  rcases mem_union.mp hc with a|b
  · obtain ⟨j,_,rfl⟩ := mem_image.mp a
    refine mem_image.mpr ⟨_,inner j,?_⟩
    have expr := trace_values z nz t rfl cubic (⟨j.val+1,by omega⟩ : Fin 4)
    change eval t (old j)=z^(j.val+1)+(z^(j.val+1))⁻¹ at expr
    rw [←spoke_norm 1 _ (units _)]
    change spoke 1 (conj (1:ℂ)) (z^(j.val+1))=2-eval t (old j)
    rw [expr]
    simp [spoke,div_eq_mul_inv]
    <;> ring
  · obtain ⟨i,_,rfl⟩ := mem_image.mp b
    exact mem_image.mpr ⟨_,outer i,(spoke_norm p _ (units _)).symm⟩

/-- Arbitrary translations, rotations and nonzero similarities of an inscribed
regular heptagon admit at most one additional point in a five-distance set. -/
theorem contains_regular_le_eight {z : ℂ} (period : z^7=1)
    (distinct : Function.Injective (fun i : Fin 7 => z^i.val))
    (A : Finset ℂ) (o w : ℂ) (hw : w≠0)
    (vertices : ∀ i : Fin 7, o+w*z^i.val ∈ A)
    (S : Finset ℝ) (small : S.card≤5)
    (distances : ∀ x∈A, ∀ y∈A, x≠y → Complex.normSq (x-y)∈S) :
    A.card≤8 := by
  classical
  let pt := fun i : Fin 7 => o+w*z^i.val
  let T := S.image (fun x => x / Complex.normSq w)
  have wn : Complex.normSq w≠0 := fun h => hw (Complex.normSq_eq_zero.mp h)
  have inject : Function.Injective pt := by
    intro i j e
    change o+w*z^i.val=o+w*z^j.val at e
    exact distinct (mul_left_cancel₀ hw (add_left_cancel e))
  have quotient (u v : ℂ) (belong : Complex.normSq ((o+w*u)-(o+w*v))∈S) :
      Complex.normSq (u-v)∈T := by
    refine mem_image.mpr ⟨_,belong,?_⟩
    rw [show (o+w*u)-(o+w*v)=w*(u-v) by ring,map_mul]
    field_simp [wn]
  have contains : A ⊆ insert o (univ.image pt) := by
    intro x inA
    by_cases centre : x=o
    · simp [centre]
    by_cases old : ∃ i : Fin 7, x=pt i
    · obtain ⟨i,rfl⟩ := old
      exact mem_insert_of_mem (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
    let p := (x-o)/w
    have xp : x=o+w*p := by dsimp [p]; field_simp [hw]; ring
    have inner (j : Fin 3) : Complex.normSq (1-z^(j.val+1))∈T := by
      let i : Fin 7 := ⟨j.val+1,by omega⟩
      have ne : (0:Fin 7)≠i := by intro h; have e := congrArg Fin.val h; dsimp [i] at e; omega
      have d := distances _ (vertices 0) _ (vertices i) (inject.ne ne)
      apply quotient
      simpa [pt,i] using d
    have outer (i : Fin 7) : Complex.normSq (p-z^i.val)∈T := by
      apply quotient
      rw [←xp]
      exact distances _ inA _ (vertices i) (fun e => old ⟨i,e⟩)
    rcases physical_one_point period distinct T (card_image_le.trans small) inner outer with z0|⟨i,h⟩
    · exact False.elim (centre (by simpa [z0] using xp))
    · exact False.elim (old ⟨i,by simpa [pt,h] using xp⟩)
  have a := card_le_card contains
  have b := card_insert_le o (univ.image pt)
  have c : (univ.image pt).card≤7 := by simpa using (card_image_le (f:=pt) (s:=univ))
  omega

end Erdos132.HeptagonAxis

#print axioms Erdos132.HeptagonAxis.physical_one_point
#print axioms Erdos132.HeptagonAxis.contains_regular_le_eight
