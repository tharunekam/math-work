import Eleven5471Singleton
import FieldExceptionalOneChart
import FieldCatalogueEmbedding

noncomputable section
namespace Erdos132.ElevenHexExterior
open scoped Classical
open Finset Erdos132.PlanarGram Erdos132.FieldTables
open Erdos132.FieldTables.Exceptional.Signature (old)
open Erdos132.FieldTables.Exceptional.Signature.Data (word5471)
open Erdos132.TwelveAxial (put)

private theorem scaled_palette {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    (h9 : (R 4)^2=(R 0)^2*9) (h7 : (R 3)^2=(R 0)^2*7) (k : Fin 5) :
    (R k.val)^2=(R 0)^2*(ElevenHexTrials.palette k:ℝ) := by
  have h1 := ElevenHexMeasurements.old_scale ctx edge (1:Fin 3)
  have h2 := ElevenHexMeasurements.old_scale ctx edge (2:Fin 3)
  fin_cases k <;> norm_num [ElevenHexTrials.palette,ElevenHexTrials.old,List.getD] at h1 h2 ⊢ <;>
    first | exact h1 | exact h2 | exact h9 | exact h7 | ring

theorem measured_palette {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    (h9 : (R 4)^2=(R 0)^2*9) (h7 : (R 3)^2=(R 0)^2*7)
    {p q : Plane} (hp : p∈A) (hq : q∈A) (ne : p≠q) :
    ∃k : Fin 5,sqDist p q=(R 0)^2*(ElevenHexTrials.palette k:ℝ) := by
  obtain ⟨k,hk,h⟩ := ctx.measured p hp q hq ne
  let i : Fin 5 := ⟨k,by omega⟩
  exact ⟨i,by rw [sqDist,h]; exact scaled_palette ctx edge h9 h7 i⟩

theorem put_metric {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    (u v : ℤ×ℤ) : sqDist (put (x 0) (x 1) (x 5) u) (put (x 0) (x 1) (x 5) v)=
      (R 0)^2*(ElevenHexTrials.delta u v:ℝ) := by
  have unit (i j : Fin 7) (ne : i≠j) (code : old word5471 i j=0) :
      sqDist (x i.val) (x j.val)=(R 0)^2 := by simp only [sqDist,edge i j ne,code]
  exact TwelveAxial.put_distance _ _ _ (unit 0 1 (by decide) (by decide +kernel))
    (unit 0 5 (by decide) (by decide +kernel)) (unit 1 5 (by decide) (by decide +kernel)) _ _

/-- Any remaining exterior point is one of the six doubled vertices of the
physical regular hexagon. Its diameter edge to the core follows from
inclusion-maximality, independently of the number of such edges. -/
theorem exterior {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    (h9 : (R 4)^2=(R 0)^2*9) (h7 : (R 3)^2=(R 0)^2*7)
    {q : Plane} (hq : q∈A) (outside : q∉physicalCore 7 x) :
    ∃ k : Fin 6,q=put (x 0) (x 1) (x 5) (ElevenHexTrials.large k.val) := by
  let s := (R 0)^2
  have sp : 0<s := pow_pos (ctx.positive 0 (by decide)) _
  have measured (i : Fin 7) : ∃k : Fin 5,sqDist q (x i.val)=s*(ElevenHexTrials.palette k:ℝ) := by
    have mem : x i.val∈physicalCore 7 x := mem_physicalCore.mpr ⟨i.val,i.isLt,rfl⟩
    apply measured_palette ctx edge h9 h7 hq (ctx.inSet mem)
    intro eq
    exact outside (eq.symm ▸ mem)
  obtain ⟨u,hu⟩ := measured 0
  obtain ⟨v,hv⟩ := measured 1
  obtain ⟨w,hw⟩ := measured 5
  let G := ElevenHexTrials.gram 0 1 5
  let D := ElevenHexTrials.raw 0 1 5 (ElevenHexTrials.palette u) (ElevenHexTrials.palette v) (ElevenHexTrials.palette w)
  have gp : 0<G := by decide +kernel
  have proj (i : Fin 7) : (G:ℝ)*sqDist q (x i.val)=s*(D i.val:ℝ) :=
    ElevenHexMeasurements.projected sp (ElevenHexMeasurements.old_metric ctx edge)
      0 1 5 i _ _ _ q hu hv hw
  have lift (i : Fin 7) (j : ℤ) := ElevenHexMeasurements.scaled_iff gp sp (proj i) j
  obtain ⟨vtx,inCore,diam⟩ := diameter_neighbour ctx.inSet ctx.maximal hq outside
  obtain ⟨i,hi,eq⟩ := mem_physicalCore.mp inCore
  let a : Fin 7 := ⟨i,hi⟩
  have nine : sqDist q (x a.val)=s*9 := by
    change (dist q (x i))^2=_
    rw [eq,diam]
    exact h9
  have each (i : Fin 7) : ∃k : Fin 5,D i.val=G*ElevenHexTrials.palette k := by
    obtain ⟨k,h⟩ := measured i
    exact ⟨k,(lift i _).mp h⟩
  obtain ⟨k,profile⟩ := ElevenHexTrials.fixed u v w ((lift 0 _).mp hu)
    ((lift 1 _).mp hv) ((lift 5 _).mp hw) each ⟨a,(lift a 9).mp (by simpa using nine)⟩
  refine ⟨k,ElevenHexMeasurements.identify sp (ElevenHexMeasurements.old_metric ctx edge) _ _ ?_⟩
  intro j
  have real := (lift j _).mpr (profile j)
  have same : ∀j : Fin 7,ElevenRoot5471HexFrame.vertex j=ElevenHexTrials.vertex j.val := by decide +kernel
  have coord := ElevenRoot5471HexFrame.axial ctx edge j
  rw [same j] at coord
  calc sqDist q (x j.val) = s*(ElevenHexTrials.d k.val j.val:ℝ) := real
    _ = s*(ElevenHexTrials.delta (ElevenHexTrials.large k.val) (ElevenHexTrials.vertex j.val):ℝ) := by
      simp only [ElevenHexTrials.d,ElevenHexTrials.candidate,if_pos k.isLt]
    _ = sqDist (put (x 0) (x 1) (x 5) (ElevenHexTrials.large k.val)) (x j.val) := by
      calc _ = sqDist (put (x 0) (x 1) (x 5) (ElevenHexTrials.large k.val))
          (put (x 0) (x 1) (x 5) (ElevenHexTrials.vertex j.val)) := (put_metric ctx edge _ _).symm
        _ = _ := congrArg (sqDist _) coord.symm

/-- The possible doubled vertices form the bipartite six-cycle under the
actual five-distance constraint. Each part therefore contributes at most
one genuine exterior site. -/
theorem outside_le_two {A : Finset Plane} {x : ℕ→Plane} {R : ℕ→ℝ}
    (ctx : ElevenCoreContext A 7 x R)
    (edge : ∀i j : Fin 7,i≠j → dist (x i.val) (x j.val)=R (old word5471 i j))
    (h9 : (R 4)^2=(R 0)^2*9) (h7 : (R 3)^2=(R 0)^2*7) :
    (A\physicalCore 7 x).card≤2 := by
  classical
  let B := A\physicalCore 7 x
  let ind (p : B) : Fin 6 := Classical.choose (exterior ctx edge h9 h7
    (mem_sdiff.mp p.property).1 (mem_sdiff.mp p.property).2)
  have actual (p : B) : p.val=put (x 0) (x 1) (x 5) (ElevenHexTrials.large (ind p).val) :=
    Classical.choose_spec (exterior ctx edge h9 h7 (mem_sdiff.mp p.property).1 (mem_sdiff.mp p.property).2)
  let side (p : B) := ElevenHexTrials.part (ind p)
  have inj : Function.Injective side := by
    intro p q same
    by_contra ne
    have separate : p.val≠q.val := fun e=>ne (Subtype.ext e)
    obtain ⟨k,h⟩ := measured_palette ctx edge h9 h7 (mem_sdiff.mp p.property).1
      (mem_sdiff.mp q.property).1 separate
    have physical : sqDist p.val q.val=(R 0)^2*(ElevenHexTrials.delta
        (ElevenHexTrials.large (ind p).val) (ElevenHexTrials.large (ind q).val):ℝ) :=
      (congrArg₂ sqDist (actual p) (actual q)).trans (put_metric ctx edge _ _)
    have eq := mul_left_cancel₀ (pow_ne_zero 2 (ctx.positive 0 (by decide)).ne') (physical.symm.trans h)
    exact ElevenHexTrials.same_part (ind p) (ind q) same k (by exact_mod_cast eq)
  simpa only [Fintype.card_coe,Fintype.card_bool] using Fintype.card_le_of_injective side inj

end Erdos132.ElevenHexExterior
#print axioms Erdos132.ElevenHexExterior.measured_palette
#print axioms Erdos132.ElevenHexExterior.put_metric
#print axioms Erdos132.ElevenHexExterior.exterior
#print axioms Erdos132.ElevenHexExterior.outside_le_two
