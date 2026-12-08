import TrueFreimanPhysicalSupportTypes
import OriginalShiftedGridDensity
import PositiveLocalModelFromTrueRowAffinity
import OriginalRowAffineOnCommonStep
import GenuineTemplateHoleDensity

open Finset Classical OMA.AP4Counting E138Regularity.Higher
open scoped BigOperators
namespace E138Regularity.PhysicalProbeSampling

/-- A fourfold witness in a possibly much smaller genuine subrow certifies
membership in the observed original row's true local additive domain. -/
theorem subrow_quad_in_original_second_difference {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A R : Finset G} (sub : A⊆R) (w : FiberQuad (A : Set G)) : w.input∈secondDifference R := by
  apply (mem_secondDifference R w.input).mpr
  exact ⟨⟨w.a,w.b,w.c,w.d,sub w.a.property,sub w.b.property,sub w.c.property,sub w.d.property,by
    dsimp [FiberQuad.input]; abel⟩⟩

/-- One common run of genuinely represented differences suffices on all
occupied original fibers. No coincidence among the actual row domains or
among their output functions is required. -/
theorem positive_original_model_of_common_four_difference_run {n p L : ℕ} [Fact p.Prime]
    (S V : Finset (Fin n → ZMod p)) (g : (Fin n → ZMod p) → ZMod p) (sub : V⊆S)
    {d : ℝ} (dp : 0<d) (mass : d*(Fintype.card (Fin n → ZMod p):ℝ)≤V.card)
    (q : ZMod p) (length : 2≤L) (fit : L≤p) (room : originalAnchorThreshold d n≤L)
    (law : ∀ i (u : Fin n → ZMod p), u∈S → IsAddFreimanHom 6
      (originalContextDomain S u i : Set (ZMod p)) Set.univ (fun z => g (Function.update u i z)))
    (run : ∀ u∈V, ∀ i, ∀ j<L,
      ∃ w : FiberQuad (originalContextDomain S u i : Set (ZMod p)), w.input=j•q) :
    ∃ (base : Fin n → ZMod p) (T : Finset (Fin n → Fin L)) (P : MvPolynomial (Fin n) (ZMod p)),
      trueAnchorDensity d n*(Fintype.card (Fin n → Fin L):ℝ)≤T.card ∧
      (∀ i, P.degreeOf i≤1) ∧ ∀ w∈T,
        let site (i : Fin n) := base i+(w i).val•q
        site∈V ∧ MvPolynomial.eval (fun i => ((w i).val:ZMod p)) P=g site := by
  classical
  let shift (w : Fin n → Fin L) (i : Fin n) := (w i).val•q
  obtain ⟨base,W,keep,member⟩ := original_shifted_grid_density V shift mass
  let site (w : Fin n → Fin L) (i : Fin n) := base i+(w i).val•q
  have original (u : Fin n → Fin L) (hu : u∈W) : site u∈V := member u hu
  have update (u : Fin n → Fin L) (i : Fin n) (z : Fin L) :
      site (Function.update u i z)=Function.update (site u) i (base i+z.val•q) := by
    funext j
    by_cases eq : j=i
    · subst j; simp [site]
    · simp [site,Function.update_of_ne eq]
  let c (z : Fin L) := (z.val:ZMod p)
  have ci : Function.Injective c := by
    intro a b h
    apply Fin.ext
    have eq := congrArg ZMod.val h
    simpa only [c,ZMod.val_natCast,Nat.mod_eq_of_lt (a.isLt.trans_le fit),
      Nat.mod_eq_of_lt (b.isLt.trans_le fit)] using eq
  have rows (i : Fin n) (u : Fin n → Fin L) (hu : u∈W) : ∃ a b : ZMod p, ∀ z : Fin L,
      Function.update u i z∈W → g (site (Function.update u i z))=a+c z*b := by
    let R := originalContextDomain S (site u) i
    let f (x : ZMod p) := g (Function.update (site u) i x)
    let I := univ.filter (fun z : Fin L => Function.update u i z∈W)
    have support (z : Fin L) (hz : z∈I) : base i+z.val•q∈R := by
      apply (mem_originalContextDomain S (site u) i _).mpr
      rw [← update]
      exact sub (original _ (mem_filter.mp hz).2)
    have nonempty : R.Nonempty := by
      refine ⟨site u i,(mem_originalContextDomain S (site u) i _).mpr ?_⟩
      simpa only [Function.update_eq_self] using sub (original u hu)
    obtain ⟨φ,zero,add,diff⟩ := freiman_local_extension R nonempty f (law i (site u) (sub (original u hu)))
    have prefix (j : ℕ) (hj : j<L) : j•q∈secondDifference R := by
      obtain ⟨x,eq⟩ := run (site u) (original u hu) i j hj
      exact eq ▸ subrow_quad_in_original_second_difference (show R⊆R from fun _ h => h) x
    have step : q∈secondDifference R := by simpa using prefix 1 (by omega)
    obtain ⟨a,linear⟩ := original_row_affine_on_common_step L (base i) q I f φ
      (secondDifference R : Set (ZMod p)) zero step prefix add
      (fun s hs t ht => diff _ (support s hs) _ (support t ht))
    refine ⟨a,φ q,?_⟩
    intro z hz
    rw [update]
    simpa only [f,c,nsmul_eq_mul] using linear z (mem_filter.mpr ⟨mem_univ _,hz⟩)
  obtain ⟨P,T,inside,degree,total,agrees⟩ := positive_local_model_of_row_affinity W
    (fun w => g (site w)) c ci rows dp keep (by omega : 0<L) room
  exact ⟨base,T,P,total,degree,fun w hw => ⟨original w (inside hw),agrees w hw⟩⟩

end E138Regularity.PhysicalProbeSampling
