import MaskReflection

namespace EFL11.MaskPalette
open EFL11.Cyclic EFL11.PaletteCheck EFL11.MaskCore

theorem pointOf_val (c : Point) : pointOf c.val = c :=
  Fin.ext (Nat.mod_eq_of_lt c.isLt)

def useTableOK (base : Array Nat) : Bool :=
  (List.range 165).all fun i => (List.range 11).all fun c =>
    decide ((base[i]?.getD 0) <<< (11*c) = useMask (i,pointOf c))

def edgeTableOK (labels : List Nat) (table : Array Nat) : Bool :=
  (List.range 165).all fun i => decide (table[i]?.getD 0 = edgeMask labels (i,0))

def lookupUse (base : Array Nat) (p : R) : Nat :=
  if p.1 < 165 then (base[p.1]?.getD 0) <<< (11*p.2.val) else useMask p

def lookupEdge (table : Array Nat) (labels : List Nat) (p : R) : Nat :=
  if p.1 < 165 then table[p.1]?.getD 0 else edgeMask labels p

theorem lookupUse_eq (base : Array Nat) (h : useTableOK base = true) :
    lookupUse base = useMask := by
  funext p
  obtain ⟨i,c⟩ := p
  by_cases hi : i < 165
  · have row := List.all_eq_true.mp h i (List.mem_range.mpr hi)
    have hc := of_decide_eq_true (List.all_eq_true.mp row c.val (List.mem_range.mpr c.isLt))
    simpa only [lookupUse, if_pos hi, pointOf_val] using hc
  · simp [lookupUse, hi]

theorem lookupEdge_eq (table : Array Nat) (labels : List Nat) (h : edgeTableOK labels table = true) :
    lookupEdge table labels = edgeMask labels := by
  funext p
  obtain ⟨i,c⟩ := p
  by_cases hi : i < 165
  · have row := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    simpa only [lookupEdge, if_pos hi, edgeMask] using row
  · simp [lookupEdge, hi]

/-- The cached checker consumes only packed masks after validating the tables once. -/
def cachedOK (base table : Array Nat) (diag : Nat) (s cs : List Nat) : Bool :=
  let rows := rawRows s cs
  let used (p : R) := (base[p.1]?.getD 0) <<< (11*p.2.val)
  let seen := scan used rows
  let allowed := diag ||| unionWith (fun p : R => table[p.1]?.getD 0) rows
  (((rows.all fun p => decide (p.1 < 165)) && seen.2) && decide (seen.1 &&& allowed = seen.1))

theorem scan_congr {α : Type} {f g : α → Nat} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    scan f xs = scan g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [scan, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem union_congr {α : Type} {f g : α → Nat} (xs : List α) (h : ∀ x ∈ xs, f x = g x) :
    unionWith f xs = unionWith g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [unionWith, h a (by simp), ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

theorem cachedOK_sound (base table : Array Nat) (diag : Nat) (s labels cs : List Nat)
    (hu : useTableOK base = true) (he : edgeTableOK labels table = true)
    (hd : diag = selfMask labels) (ho : orderOK labels = true)
    (hc : cachedOK base table diag s cs = true) : hasPalette (decodeState s) := by
  let rows := rawRows s cs
  let f := fun p : R => (base[p.1]?.getD 0) <<< (11*p.2.val)
  let e := fun p : R => table[p.1]?.getD 0
  change (((rows.all fun p => decide (p.1 < 165)) && (scan f rows).2) &&
    decide ((scan f rows).1 &&& (diag ||| unionWith e rows) = (scan f rows).1)) = true at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc] at hc
  obtain ⟨valid,dis,sub⟩ := hc
  have hf : scan f rows = scan useMask rows := scan_congr _ fun p hp => by
    have h := congrFun (lookupUse_eq base hu) p
    simpa only [lookupUse, if_pos (valid p hp), f] using h
  have hE : unionWith e rows = unionWith (edgeMask labels) rows := union_congr _ fun p hp => by
    have h := congrFun (lookupEdge_eq table labels he) p
    simpa only [lookupEdge, if_pos (valid p hp), e] using h
  apply fastOK_sound s labels cs
  change (((orderOK labels && (rows.all fun p => decide (p.1 < 165))) &&
    (scan useMask rows).2) && decide ((scan useMask rows).1 &&& allowedMask labels rows =
      (scan useMask rows).1)) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
  exact ⟨ho,valid,by simpa only [hf] using dis,by simpa only [hf,hd,hE,allowedMask] using sub⟩

#print axioms cachedOK_sound
end EFL11.MaskPalette
