import CappedElevenMeasured
import FieldRegisteredActual

namespace Erdos132.CappedEleven
open Finset Erdos132.FieldTables Erdos132.FieldSpoke (Model)
open Erdos132.FourCoefficient (eval)
open Erdos132.FieldSpoke.PlaneFrame
open Erdos132.FieldReparam.Gram (NormalizedCore)
open Erdos132.FieldQuota (Root)
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

private theorem lookup_map {α β : Type*} (xs : List α) (f : α → β) (a : α) (b : β)
    {i : Nat} (hi : i<xs.length) : (xs.map f).getD i b=f (xs.getD i a) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using hi)

private theorem lookup_snoc {α : Type*} (xs : List α) (last d : α) {i : Nat}
    (small : i<xs.length) : (xs++[last]).getD i d=xs.getD i d := by
  induction xs generalizing i with
  | nil => simp at small
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih (by simpa using small)

private theorem lookup_last {α : Type*} (xs : List α) (last d : α) :
    (xs++[last]).getD xs.length d=last := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih


def excess (m : Model) (q : Root) : Bool :=
  m.groups.all fun g=>(Erdos132.FieldQuota.choices (11-m.n) g.words).all fun ws =>
    (List.range 4).any (fun k=>decide (13<Erdos132.FieldQuota.observed q ws k))

/-- One assigned short label already has fourteen observed old or cross pairs.
All other inter-outside distances may be discarded in this lower bound. -/
theorem prefix_excludes {A : Finset Plane} {x : Nat → Plane} {R : Nat → ℝ}
    {m : Model} {q : Root} (ctx : Context A m.n x R) (reg : Registered m q)
    (indexed : Erdos132.FieldQuota.PairIndices.paletteOK m=true)
    (sizeCore : m.n=6 ∨ m.n=7 ∨ m.n=8 ∨ m.n=9) (four : m.palette.length=4)
    (norm : NormalizedCore m x (fun k=>(R k.val)^2)) (test : excess m q=true) : False := by
  classical
  have npos : 0<m.n := by rcases sizeCore with h|h|h|h <;> omega
  obtain ⟨s,t,sp,chart,site,inject,rec,scale⟩ := measured ctx reg npos four norm
  let sites := A\physicalCore m.n x
  have sizeOut : sites.card=11-m.n := by
    dsimp only [sites]
    rw [card_sdiff_of_subset ctx.inSet,ctx.size,core_card ctx]
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0<sites.card by rcases sizeCore with h|h|h|h <;> omega)
  have coverA (p : Plane) (hp : p∈A) : p∈sites ∨ ∃ i<m.n,x i=p := by
    by_cases yes : p∈physicalCore m.n x
    · exact Or.inr (mem_physicalCore.mp yes)
    · exact Or.inl (mem_sdiff.mpr ⟨hp,yes⟩)
  obtain ⟨_,_,linked,_,_,_,short,_⟩ := reg
  let D := (R 4)^2/s
  let old := m.palette.map (fun z => eval z t)
  have len : old.length=4 := by simpa [old] using four
  have radius (k : Nat) (hk : k<4) : old.getD k 0=(R k)^2/s := by
    rw [show old.getD k 0=eval (m.palette.getD k FieldSpoke.zero) t from
      lookup_map m.palette (fun z => eval z t) FieldSpoke.zero 0 (by omega)]
    have e := scale ⟨k,hk⟩
    dsimp only at e
    apply (eq_div_iff sp.ne').2
    linarith only [e]
  have inside (k : Nat) (hk : k<4) : (R k)^2/s∈old := by
    rw [←radius k hk]
    have small : k<old.length := by omega
    have member : old[k]∈old := List.mem_iff_getElem.mpr ⟨k,small,rfl⟩
    simpa [List.getD_eq_getElem?_getD,small] using member
  have fresh : D∉old := by
    intro has
    obtain ⟨k,hk,atK⟩ := List.mem_iff_getElem.mp has
    have val : old.getD k 0=D := by simpa [List.getD_eq_getElem?_getD,hk] using atK
    have less := ctx.top k (by omega)
    have nn := ctx.nonneg k (by omega)
    have sq : (R k)^2=(R 4)^2 := by
      rw [radius k (by omega)] at val
      change (R k)^2/s=(R 4)^2/s at val
      field_simp [sp.ne'] at val
      exact val
    nlinarith
  have allowed (u : Plane) (hu : u∈A) (v : Plane) (hv : v∈A) (ne : u≠v) :
      length s u v∈old ∨ length s u v=D := by
    obtain ⟨k,hk,e⟩ := ctx.measured u hu v hv ne
    by_cases last : k=4
    · right
      simp only [length,sqDist,e,last,D]
    · left
      simpa only [length,sqDist,e] using inside k (by omega)
  have squares (k : Nat) (hk : k≤4) : (R k)^2=s*(old++[D]).getD k 0 := by
    rcases lt_or_eq_of_le hk with small|rfl
    · rw [lookup_snoc old D 0 (by omega),radius k small]
      field_simp [sp.ne']
    · have endVal : (old++[D]).getD 4 0=D := by simpa only [len] using lookup_last old D 0
      rw [endVal]
      dsimp [D]
      field_simp [sp.ne']
  have nd := evaluated_palette chart indexed fresh
  let word := physicalWord m s t x
  let L := splitEdges m x sites word
  let labels := edgeLabel m s t
  let outer := FieldQuota.oriented sites word
  let ws := sites.toList.map word
  have total := partition_complete A sites m x word inject ctx.size sizeOut sizeCore coverA indexed
  have metric (k) (hk : k≤4) (e : Plane × Plane) (he : e∈L) :
      labels e=k ↔ dist e.1 e.2=R k := by
    have both : e∈A.offDiag := by
      apply Finset.mem_toList.mp
      exact total.mem_iff.mp (List.mem_append_left _ he)
    obtain ⟨u,v,ne⟩ := mem_offDiag.mp both
    exact label_iff_distance sp (ctx.nonneg k hk) nd (allowed _ u _ v ne) (by omega) (squares k hk)
  have wsND : ws.Nodup := List.Nodup.map_on
    (fun u hu v hv => inject (Finset.mem_toList.mp hu) (Finset.mem_toList.mp hv)) (by simp)
  have order (w) : w∈ws ↔ w∈sites.image word := by simp [ws]
  have parts : (FieldQuota.prefixColours q ws++outer.map labels).Perm (L.map labels) := by
    change List.Perm _ (((coreEdges m x++crossEdges m x sites.toList)++outer).map (edgeLabel m s t))
    rw [List.map_append,prefix_colours chart indexed fresh linked sites.toList] <;> exact List.Perm.refl _
  obtain ⟨g,hg,_,gval⟩ := rec p hp
  have coeff := Erdos132.FieldSpoke.AnchorCover.coefficients short
  have sep : Erdos132.FieldSpoke.separated m m.groups=true := by
    have h := chart.checked
    unfold Erdos132.FieldSpoke.Model.check at h
    simp only [Bool.and_eq_true] at h
    tauto
  have inGroup (u : Plane) (hu : u∈sites) : word u∈g.words := by
    obtain ⟨k,hk,wordIn,val⟩ := rec u hu
    have eq := Erdos132.FieldSpoke.same_group_of_measured_radius chart.root chart.irreducible sep hk hg
      (coeff.2 k hk) (coeff.2 g hg) val gval
    subst k
    exact wordIn
  let selected := Erdos132.FieldQuota.selectedWords sites word g.words
  have chosen := Erdos132.FieldQuota.choices_of_sublist (Erdos132.FieldQuota.selected_sublist sites word g.words)
  have length := (Erdos132.FieldQuota.selected_length sites word inject inGroup).trans sizeOut
  rw [length] at chosen
  have rowProof := List.all_eq_true.mp (List.all_eq_true.mp test g hg) selected chosen
  obtain ⟨k,hk,more⟩ := List.any_eq_true.mp rowProof
  have lower : 13<Erdos132.FieldQuota.observed q selected k := of_decide_eq_true more
  have perm := Erdos132.FieldQuota.selected_perm sites word g.words ws inGroup wsND order
  have numeric := Erdos132.FieldQuota.observed_permutation q perm k
  have joined := parts.count_eq k
  rw [List.count_append,←Erdos132.FieldQuota.observed_as_count] at joined
  have actual := Erdos132.FieldQuota.physical_count A L total labels k (R k) (metric k (by
    have := List.mem_range.mp hk;omega))
  have capped := ctx.capped (R k)
  change Erdos132.FieldQuota.observed q selected k=Erdos132.FieldQuota.observed q ws k at numeric
  omega

end Erdos132.CappedEleven
#print axioms Erdos132.CappedEleven.prefix_excludes
