import ElevenOutsideMeasured
import ElevenEightLinkGeometry
import FieldPhysicalPage18

noncomputable section
namespace Erdos132.ElevenRoot5517
open Finset Erdos132.FieldTables Erdos132.FieldTables.CatalogueWord
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldSpoke.Data (r5517_0)
open Erdos132.FourCoefficient (eval constant)
open Erdos132.ElevenEightRootLinks (core spoke link gram)
open Erdos132.Coverage.Catalogue (Id)
open scoped Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 15000000

private def row : Erdos132.ElevenEightRootLinks.Chart :=
  ⟨5517,0x6db6930da0c34c149b088,[4,7,3,1],9,[0x8b6a1,0x41985a,0x99313,0x40b4cc]⟩
private def packet : Erdos132.FieldSpoke.RadiusGroup :=
  ⟨row.arms,constant 27,constant 3⟩
private def bin (w : ℕ) : Bool := decide (w=0x8b6a1 ∨ w=0x41985a)

/-- Distinct words in the same bin have squared separation 13, above the true
diameter square 9. The factor in the table is the squared Gram denominator. -/
private theorem same_bin {u v : ℕ} (hu : u∈row.arms) (hv : v∈row.arms)
    (different : u≠v) (same : bin u=bin v) : 9*gram row<link row u v := by
  have finite : row.arms.all (fun a=>row.arms.all (fun b=>
      decide (a=b ∨ bin a≠bin b ∨ 9*gram row<link row a b)))=true := by decide +kernel
  have pair : u=v ∨ bin u≠bin v ∨ 9*gram row<link row u v :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp finite u hu) v hv)
  exact (pair.resolve_left different).resolve_left (fun h=>h same)

theorem exclude : RootExcluded 8 (word 8 (5517:Id)) := by
  have rebase : word 8 (5517:Id)=Erdos132.ElevenSpectrum.Root5517.spectrum.word := by decide +kernel
  rw [rebase]
  intro A x R ctx old
  classical
  have norm := Erdos132.FieldReparam.Gram.physical_5517 x (fun k=>(R k.val)^2)
    ctx.square_injective ctx.square_positive old
  obtain ⟨s,t,sp,ch,ext,inj,rec,_⟩ := Erdos132.ElevenOutsideWords.measured
    (m:=r5517_0) ctx model_5517_0 (by decide) (by decide) norm
  let O := A\physicalCore 8 x
  let w := physicalWord r5517_0 s t x
  have size : O.card=3 := by
    dsimp only [O]
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,core_card ctx]
  have data (p : Plane) (hp : p∈O) :
      w p∈row.arms ∧ (R 4)^2/s=9 := by
    obtain ⟨g,hg,word,ratio⟩ := rec p hp
    change g∈[packet] at hg
    have eq := List.mem_singleton.mp hg
    subst g
    refine ⟨word,?_⟩
    norm_num [packet,constant,eval] at ratio
    linarith only [ratio]
  obtain ⟨first,hfirst⟩ := Finset.card_pos.mp (show 0<O.card by omega)
  have cap : (R 4)^2=9*s := (div_eq_iff sp.ne').mp (data first hfirst).2
  have diameter (p : Plane) (hp : p∈O) (z : Plane) (hz : z∈O) : sqDist p z≤9*s := by
    rw [←cap]
    by_cases h : p=z
    · subst z
      simp [sqDist,sq_nonneg]
    · obtain ⟨k,hk,e⟩ := ctx.measured p (Finset.mem_sdiff.mp hp).1 z (Finset.mem_sdiff.mp hz).1 h
      simp only [sqDist,e]
      rcases lt_or_eq_of_le hk with small|rfl
      · exact pow_le_pow_left₀ (ctx.nonneg k hk) (ctx.top k small).le 2
      · exact le_rfl
  have edges (i j : Fin 3) : sqDist (x i.val) (x j.val)=s*(core row i.val j.val:ℝ) := by
    have enc : ∀ a b : Fin 3, Erdos132.FieldSpoke.edge r5517_0 a.val b.val=constant (core row a.val b.val) := by decide +kernel
    have raw := (ch.realizes i.val (by change i.val<8; omega) j.val (by change j.val<8; omega)).2
    rw [enc i j] at raw
    have out : sqDist (x i.val) (x j.val)/s=(core row i.val j.val:ℝ) := by
      simpa [length,constant,eval] using raw.symm
    simpa only [mul_comm] using (div_eq_iff sp.ne').mp out
  have spokes (p : Plane) (hp : p∈O) (i : Fin 3) :
      sqDist p (x i.val)=s*(spoke row (w p) i.val:ℝ) := by
    obtain ⟨belongs,fresh⟩ := data p hp
    have h := spoke_at_site (i:=i.val) sp (by decide) (ext p hp) (by change i.val<8; omega)
    change sqDist p (x i.val)=s*measuredSpoke r5517_0 t ((R 4)^2/s) (w p) i.val at h
    rw [h,fresh]
    congr 1
    change w p∈[0x8b6a1,0x41985a,0x99313,0x40b4cc] at belongs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at belongs
    rcases belongs with e|e|e|e <;> rw [e] <;> fin_cases i <;>
      norm_num [measuredSpoke,r5517_0,eval,Erdos132.FieldQuota.digit,spoke,row,List.getD]
  have chartSpokes (p : Plane) (hp : p∈O) (i : Fin 3) :
      sqDist p (![x 0,x 1,x 2] i)=s*(spoke row (w p) i.val:ℝ) := by
    fin_cases i <;> exact spokes p hp _
  have injection : Set.InjOn (fun p=>bin (w p)) (O : Set Plane) := by
    intro p hp z hz same
    by_contra bad
    have diff : w p≠w z := fun eq=>bad (inj hp hz eq)
    have strict := same_bin (data p hp).1 (data z hz).1 diff same
    have realStrict : 9*(gram row:ℝ)<(link row (w p) (w z):ℝ) := by exact_mod_cast strict
    have positive : 0<(gram row:ℝ) := by
      exact_mod_cast (by decide +kernel : (0:ℤ)<gram row)
    have eq := Erdos132.ElevenEightLinkGeometry.scaled_link row (w p) (w z)
      (x 0) (x 1) (x 2) p z sp (edges 0 1) (edges 0 2) (edges 1 2) (chartSpokes p hp) (chartSpokes z hz)
    have over := mul_lt_mul_of_pos_left realStrict sp
    have under := mul_le_mul_of_nonneg_left (diameter p hp z hz) positive.le
    nlinarith only [eq,over,under]
  have le : (O.image (fun p=>bin (w p))).card≤2 := by
    simpa using Finset.card_le_univ (O.image (fun p=>bin (w p)))
  rw [Finset.card_image_of_injOn injection,size] at le
  omega

theorem excluded_5517 : GlobalRootExcluded 8 (word 8 (5517:Id)) := global_of_excluded exclude
end Erdos132.ElevenRoot5517
#print axioms Erdos132.ElevenRoot5517.excluded_5517
