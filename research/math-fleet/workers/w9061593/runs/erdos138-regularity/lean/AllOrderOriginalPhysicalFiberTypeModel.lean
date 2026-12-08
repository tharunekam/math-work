import TrueSupportTypeLocalAffinities
import OriginalShiftedGridDensity
import QuantitativeSmallStepSharedFreiman

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical MvPolynomial E138Regularity.Higher OMA.AP4Counting
open scoped BigOperators

/-- Positive local tensor geometry on an arbitrary nonrectangular
original support. The only catalogued data are the true distinct
one-dimensional support sets; the number of original contexts and the
number of different maps on each support do not appear in the rank. -/
theorem all_order_original_model_from_physical_fiber_types {p n : ℕ} [Fact p.Prime] {J : Type*} [Fintype J]
    (S V : Finset (Fin n→ZMod p)) (g : (Fin n→ZMod p)→ZMod p) (sub : V⊆S)
    {d : ℝ} (dp : 0<d) (mass : d*(Fintype.card (Fin n→ZMod p):ℝ)≤V.card)
    (law : ∀ i u, u∈S → IsAddFreimanHom 6 (originalContextDomain S u i : Set (ZMod p)) Set.univ
      (fun z => g (Function.update u i z)))
    (axis : J→Fin n) (A : J→Finset (ZMod p)) (nonempty : ∀ t, (A t).Nonempty)
    (catalogue : ∀ u∈V, ∀ i, ∃ t, axis t=i ∧ originalContextDomain S u i=A t)
    (r : J→ℕ) (rpos : ∀ t, 1≤r t) (dense : ∀ t, 1≤density (A t)*(4:ℝ)^(r t)) :
    ∃ sets : J→Finset (AddChar (ZMod p) ℂ),
      (∀ t, (sets t).card≤⌈128*(Real.log 2+
        ((4096*(r t)^2*(r t+2)^2:ℕ):ℝ)*Real.log (1/density (A t)))⌉₊) ∧
      ∀ (C H : ℕ) (R ρ : ℝ), 0<C → 1<H → H<p → C*H^2≤p → 1≤R →
        ((∑ t, (sets t).card:ℕ):ℝ)≤R → 0<ρ → ρ≤1 →
        (∀ t, ρ≤density (A t)/(8*max 1 ((sets t).card:ℝ))) →
        16*R*Real.log (64/ρ)≤Real.log (H:ℝ) →
        (originalAnchorThreshold d n:ℝ)≤Real.exp (Real.log (H:ℝ)/(16*R)) →
        ∃ (q L : ℕ) (base : Fin n→ZMod p) (T : Finset (Fin n→Fin L)) (P : MvPolynomial (Fin n) (ZMod p)),
          0<q ∧ 0<L ∧ (q:ZMod p)≠0 ∧ C*(q*L)≤p ∧
          Real.exp (Real.log (H:ℝ)/(16*R))≤(L:ℝ) ∧
          trueAnchorDensity d n*(Fintype.card (Fin n→Fin L):ℝ)≤T.card ∧ (∀ i,P.degreeOf i≤1) ∧
          ∀ z∈T, let site (i : Fin n) := base i+(z i).val • (q:ZMod p)
            site∈V ∧ MvPolynomial.eval (fun i => ((z i).val:ZMod p)) P=g site := by
  classical
  let row (t : J) := actualContextTypeVector S g (axis t) (A t)
  have laws (t : J) : IsAddFreimanHom 6 (A t : Set (ZMod p)) Set.univ (row t) :=
    actual_context_type_vector_law S g (axis t) (A t) (law _)
  obtain ⟨sets,ranked,step⟩ := quantitative_small_step_shared_freiman A nonempty row laws r rpos dense
  refine ⟨sets,ranked,?_⟩
  intro C H R ρ cp hb hp ec rlo rc ρp ρc radius reserve anchors
  obtain ⟨q,L,slope,qp,lp,nz,span,length,coordinate⟩ :=
    step C H R ρ hb hp ec rlo rc ρp ρc radius reserve
  let shift (w : Fin n→Fin L) (i : Fin n) := (w i).val • (q:ZMod p)
  obtain ⟨base,W,keep,member⟩ := original_shifted_grid_density V shift mass
  let cell (i : Fin n) (z : Fin L) := base i+z.val • (q:ZMod p)
  choose offset affine using (fun t : J => coordinate t (base (axis t)))
  let c (z : Fin L) := (z.val:ZMod p)
  have fit : L≤p := by
    calc
      _ ≤ q*L := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L qp
      _ ≤ C*(q*L) := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right (q*L) cp
      _ ≤ p := span
  have inj : Function.Injective c := by
    intro a b eq
    apply Fin.ext
    have e := congrArg ZMod.val eq
    simpa only [c,ZMod.val_natCast,Nat.mod_eq_of_lt (a.isLt.trans_le fit),
      Nat.mod_eq_of_lt (b.isLt.trans_le fit)] using e
  have original (w : Fin n→Fin L) (hw : w∈W) : (fun i => cell i (w i))∈V := member w hw
  have rows := true_support_type_local_affinities S g axis A cell W c (fun w hw => sub (original w hw))
    (fun w hw => catalogue _ (original w hw)) offset slope (by
      intro t z belongs
      funext u
      have h := congrFun (affine t z.val z.isLt belongs) u
      simpa only [row,cell,c,Pi.add_apply,Pi.smul_apply,nsmul_eq_mul] using h)
  obtain ⟨P,T,subset,degree,total,agree⟩ := positive_local_model_of_row_affinity W
    (fun w => g (fun i => cell i (w i))) c inj rows dp keep lp (by exact_mod_cast anchors.trans length)
  exact ⟨q,L,base,T,P,qp,lp,nz,span,length,total,degree,
    fun z hz => ⟨original z (subset hz),agree z hz⟩⟩

end E138Regularity.PhysicalProbeSampling
