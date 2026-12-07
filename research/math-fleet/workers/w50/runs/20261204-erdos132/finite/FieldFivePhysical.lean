import FieldGramNormalized
import FieldRegisteredActual

namespace Erdos132.FieldTables
open Finset
open Erdos132.FourCoefficient (eval)
open Erdos132.FieldSpoke (Model)
open Erdos132.FieldSpoke.PlaneFrame (Exterior length)
open Erdos132.FieldReparam.Gram (NormalizedCore)
open Erdos132.FieldQuota (Root)
open Erdos132.PlanarGram (Plane sqDist)
open OMA.S_erdos_132 (pairMultiplicity)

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

/-- The physical hypotheses use the original five distances of A. All
normalized palettes, exterior records, edge labels, and site orderings are
constructed internally. A maximal diameter-independent core gives the hit
hypothesis, since adjoining any outside site must introduce the diameter. -/
theorem exclude_five_physical (A sites : Finset Plane) (m : Model) (q : Root)
    (registered : Registered m q) (indexed : FieldQuota.PairIndices.paletteOK m=true)
    (x : Nat → Plane) (R : Nat → ℝ)
    (norm : NormalizedCore m x (fun k => (R k.val)^2))
    (four : m.palette.length=4)
    (sizeA : A.card=11) (sizeCore : m.n=6 ∨ m.n=7 ∨ m.n=8 ∨ m.n=9)
    (sizeOut : sites.card=11-m.n) (subA : sites⊆A) (inA : ∀ i<m.n,x i∈A)
    (distinct : ∀ i<m.n, ∀ j<m.n, i≠j → x i≠x j)
    (outside : ∀ p∈sites, ∀ i<m.n, p≠x i)
    (coverA : ∀ p∈A,p∈sites ∨ ∃ i<m.n,x i=p)
    (hit : ∀ p∈sites,∃ i<m.n,dist p (x i)=R 4)
    (nonneg : ∀ k≤4,0≤R k) (top : ∀ k<4,R k<R 4)
    (all : ∀ u∈A,∀ v∈A,u≠v → ∃ k≤4,dist u v=R k)
    (rare : pairMultiplicity A (R 4)≤7) (popular : ∀ k<4,12≤pairMultiplicity A (R k)) : False := by
  classical
  obtain ⟨s,t,sp,root,re,scale⟩ := norm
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
    have less := top k (by omega)
    have nn := nonneg k (by omega)
    have sq : (R k)^2=(R 4)^2 := by
      rw [radius k (by omega)] at val
      change (R k)^2/s=(R 4)^2/s at val
      field_simp [sp.ne'] at val
      exact val
    nlinarith
  have allowed (u : Plane) (hu : u∈A) (v : Plane) (hv : v∈A) (ne : u≠v) :
      length s u v∈old ∨ length s u v=D := by
    obtain ⟨k,hk,e⟩ := all u hu v hv ne
    by_cases last : k=4
    · right
      simp only [length,sqDist,e,last,D]
    · left
      simpa only [length,sqDist,e] using inside k (by omega)
  have exterior (p : Plane) (hp : p∈sites) : Exterior m s t D x p := by
    refine ⟨?_,fresh,?_,?_⟩
    · intro i hi
      exact div_ne_zero (PlanarGram.sqDist_pos (outside _ hp i hi)).ne' sp.ne'
    · obtain ⟨i,hi,e⟩ := hit p hp
      exact ⟨i,hi,by simp [length,sqDist,D,e]⟩
    · intro i hi
      exact allowed p (subA hp) (x i) (inA i hi) (outside _ hp i hi)
  have squares (k : Nat) (hk : k≤4) : (R k)^2=s*(old++[D]).getD k 0 := by
    rcases lt_or_eq_of_le hk with small|rfl
    · rw [lookup_snoc old D 0 (by omega),radius k small]
      field_simp [sp.ne']
    · have endVal : (old++[D]).getD 4 0=D := by simpa only [len] using lookup_last old D 0
      rw [endVal]
      dsimp [D]
      field_simp [sp.ne']
  have diameter (p : Plane) (hp : p∈sites) (v : Plane) (hv : v∈sites) : sqDist p v≤s*D := by
    have cap : s*D=(R 4)^2 := by dsimp [D]; field_simp [sp.ne']
    rw [cap]
    by_cases eq : p=v
    · subst v
      simp [sqDist,sq_nonneg]
    · obtain ⟨k,hk,e⟩ := all p (subA hp) v (subA hv) eq
      simp only [sqDist,e]
      rcases lt_or_eq_of_le hk with small|rfl
      · exact pow_le_pow_left₀ (nonneg k hk) (top k small).le 2
      · exact le_rfl
  let key (p : Plane) := if h : p∈sites then ((Fintype.equivFin (↥sites)) ⟨p,h⟩).val else 0
  have inj : Set.InjOn key (sites : Set Plane) := by
    intro p hp v hv eq
    simp only [key,dif_pos (show p∈sites from hp),dif_pos (show v∈sites from hv)] at eq
    exact congrArg Subtype.val ((Fintype.equivFin (↥sites)).injective (Fin.ext eq))
  have ne : sites.Nonempty := Finset.card_pos.mp (by rcases sizeCore with h|h|h|h <;> omega)
  exact exclude_actual_registered A sites m q registered indexed x sp root re distinct exterior ne
    sizeA sizeCore sizeOut coverA key inj allowed R nonneg squares rare popular diameter

end Erdos132.FieldTables
#print axioms Erdos132.FieldTables.exclude_five_physical
