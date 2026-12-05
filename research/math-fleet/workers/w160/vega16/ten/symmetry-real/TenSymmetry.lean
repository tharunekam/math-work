import TenCover

namespace W160TenSymmetry
open W160TenPacket W160TenMeaning W160TenCover W160Subdivision
open scoped BigOperators

/-- Each row is a nonnegative barycentric representation of one relabelled endpoint. -/
theorem rows_cover (src dst : Array ℕ) (e : V ≃ V) (D : V → ℕ) (N : V → V → ℕ)
    (h : ∀ i, 0 < D i ∧ (∑ k, N i k) = D i ∧ ∀ x : V,
      (∑ k : V, N i k * digit src[k.val]! x.val) =
        D i * digit dst[i.val]! (e x).val) (i : V) :
    Covers (mass src) (fun x => mass dst i (e x)) := by
  obtain ⟨hd, hsum, hcoord⟩ := h i
  have hd' : (0 : ℝ) < D i := by exact_mod_cast hd
  refine ⟨fun k => (N i k : ℝ) / D i, fun k => by positivity, ?_, ?_⟩
  · have hs : (∑ k, (N i k : ℝ)) = D i := by exact_mod_cast hsum
    rw [← Finset.sum_div, hs, div_self (ne_of_gt hd')]
  · intro x
    have hc : (∑ k : V, (N i k : ℝ) * (digit src[k.val]! x.val : ℝ)) =
        (D i : ℝ) * (digit dst[i.val]! (e x).val : ℝ) := by exact_mod_cast hcoord x
    simp only [mass, div_mul_div_comm, ← Finset.sum_div]
    rw [hc]
    field_simp [ne_of_gt hd'] <;> ring

/-- Pull the target weighting through a graph automorphism, apply the donor theorem,
and push its sparse half back. Inclusion is checked at the simplex endpoints. -/
theorem transfer (src dst : Array ℕ) (e : V ≃ V)
    (hrel : ∀ x y, rel (e x) (e y) ↔ rel x y)
    (inside : ∀ i, Covers (mass src) (fun x => mass dst i (e x)))
    (good : Good src) : Good dst := by
  intro w hw
  obtain ⟨a,ha,h1,hcoords⟩ := hw
  choose b hb bsum bcoords using inside
  have lifted : Covers (mass src) (fun x => w (e x)) := by
    refine ⟨fun k => ∑ i, a i * b i k, fun k => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha i) (hb i k), ?_, ?_⟩
    · calc
        (∑ k, ∑ i, a i * b i k) = ∑ i, ∑ k, a i * b i k := Finset.sum_comm
        _ = ∑ i, a i := Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum, bsum i, mul_one]
        _ = 1 := h1
    · intro x
      calc
        (∑ k, (∑ i, a i * b i k) * mass src k x) =
            ∑ i, a i * (∑ k, b i k * mass src k x) := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        _ = ∑ i, a i * mass dst i (e x) := Finset.sum_congr rfl fun i _ => by rw [bcoords i x]
        _ = w (e x) := hcoords (e x)
  obtain ⟨t,ht,htotal,hedge⟩ := good (fun x => w (e x)) lifted
  refine ⟨fun x => t (e.symm x), fun x => ?_, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using ht (e.symm x)
  · exact (Equiv.sum_comp e.symm t).trans htotal
  · have cost : W160Interpolation.edge rel (fun x => t (e.symm x)) (fun x => t (e.symm x)) =
        W160Interpolation.edge rel t t := by
      unfold W160Interpolation.edge
      apply Fintype.sum_equiv e.symm
      intro x
      apply Fintype.sum_equiv e.symm
      intro y
      have he : rel x y ↔ rel (e.symm x) (e.symm y) := by
        simpa only [Equiv.apply_symm_apply] using hrel (e.symm x) (e.symm y)
      simp only [he]
    exact cost.le.trans hedge

end W160TenSymmetry
