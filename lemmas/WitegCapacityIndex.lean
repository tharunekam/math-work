module
prelude
public import Init.Data.List.MinMax
public import Init.Data.List.Lemmas
public import Init.Data.List.Impl
public import Init.ByCases
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Order
public import Init.Data.Nat.MinMax
public import Init.Omega
public import Init.WFTactics

@[expose] public section
namespace WitegCapacityIndex

abbrev Pair := Nat × Nat

def leastTag (d : Nat) (tags : List Nat) : Nat :=
  ((tags.filter (fun q => d % q == 0)).min?).getD 0

def charge (tags : List Nat) (v : Pair) : Option Pair :=
  if 1 < v.2 then some (v.1, leastTag v.2 tags) else none

def pays (tags : List Nat) (q d : Nat) : Bool :=
  decide (1 < d) && tags.contains q && decide (q ∣ d) &&
    tags.all (fun t => decide (t ∣ d → q ≤ t))

theorem pays_iff_least {q d : Nat} {tags : List Nat} (pos : 0 < q) :
    pays tags q d = true ↔ 1 < d ∧ q = leastTag d tags := by
  let ds := tags.filter (fun t => d % t == 0)
  have mem (t : Nat) : t ∈ ds ↔ t ∈ tags ∧ t ∣ d := by
    simp [ds, Nat.dvd_iff_mod_eq_zero]
  have iff : ds.min? = some q ↔ q ∈ tags ∧ q ∣ d ∧ ∀ t ∈ tags, t ∣ d → q ≤ t := by
    rw [List.min?_eq_some_iff, mem]
    constructor
    · rintro ⟨⟨hq,hd⟩,le⟩
      exact ⟨hq,hd,fun t ht div => le t ((mem _).mpr ⟨ht,div⟩)⟩
    · rintro ⟨hq,hd,le⟩
      exact ⟨⟨hq,hd⟩,fun t ht => le _ ((mem _).mp ht).1 ((mem _).mp ht).2⟩
  have op : ds.min? = some q ↔ q = ds.min?.getD 0 := by
    cases ds.min? with
    | none => simp [Nat.ne_of_gt pos]
    | some n => simp [eq_comm]
  change pays tags q d = true ↔ 1 < d ∧ q = ds.min?.getD 0
  rw [← op, iff]
  simp [pays, and_assoc, Decidable.imp_iff_not_or]

def fastFloor (tags : List Nat) (q a : Nat) (xs : List Pair) : Nat :=
  (xs.filterMap (charge tags)).foldl (fun acc (p,r) => if q == r then min acc p else acc) a

def referenceFloor (tags : List Nat) (q a : Nat) (xs : List Pair) : Nat :=
  ((xs.filter (fun v => pays tags q v.2)).map Prod.fst).foldr Nat.min a

private theorem le_fast (tags : List Nat) (q b : Nat) (xs : List Pair) (a : Nat) :
    b ≤ fastFloor tags q a xs ↔ b ≤ a ∧
      ∀ v ∈ xs, 1 < v.2 → q = leastTag v.2 tags → b ≤ v.1 := by
  induction xs generalizing a with
  | nil => simp [fastFloor]
  | cons v xs ih =>
    rcases v with ⟨p,d⟩
    by_cases hd : 1 < d
    · by_cases same : q = leastTag d tags
      · simp only [fastFloor, List.filterMap_cons, charge, hd, if_true,
          List.foldl_cons, same, beq_self_eq_true] at ⊢
        change (b ≤ fastFloor tags (leastTag d tags) (min a p) xs) ↔ _
        have eq := ih (min a p)
        rw [same] at eq
        rw [eq]
        simp [Nat.le_min, List.mem_cons, hd, and_assoc]
      · simp only [fastFloor, List.filterMap_cons, charge, hd, if_true, List.foldl_cons,
          beq_eq_false_iff_ne.mpr same]
        change b ≤ fastFloor tags q a xs ↔ _
        rw [ih]
        simp [same, List.mem_cons]
    · simp only [fastFloor, List.filterMap_cons, charge, hd, if_false]
      change b ≤ fastFloor tags q a xs ↔ _
      rw [ih]
      simp [hd, List.mem_cons]

private theorem le_reference (tags : List Nat) (q b : Nat) (xs : List Pair) (a : Nat) :
    b ≤ referenceFloor tags q a xs ↔ b ≤ a ∧
      ∀ v ∈ xs, pays tags q v.2 = true → b ≤ v.1 := by
  induction xs with
  | nil => simp [referenceFloor]
  | cons v xs ih =>
    by_cases h : pays tags q v.2 = true
    · simp only [referenceFloor, List.filter_cons, h, if_true, List.map_cons, List.foldr_cons]
      change b ≤ min v.1 (referenceFloor tags q a xs) ↔ _
      rw [Nat.le_min, ih]
      simp [List.mem_cons, h, and_left_comm]
    · simp only [referenceFloor, List.filter_cons, h]
      change b ≤ referenceFloor tags q a xs ↔ _
      rw [ih]
      simp [List.mem_cons, h]

theorem fast_eq_reference {tags : List Nat} {q a : Nat} {xs : List Pair} (pos : 0 < q) :
    fastFloor tags q a xs = referenceFloor tags q a xs := by
  have bounds (b : Nat) : b ≤ fastFloor tags q a xs ↔ b ≤ referenceFloor tags q a xs := by
    rw [le_fast,le_reference]
    simp only [pays_iff_least pos, and_imp]
  exact Nat.le_antisymm ((bounds _).mp (Nat.le_refl _)) ((bounds _).mpr (Nat.le_refl _))

end WitegCapacityIndex
