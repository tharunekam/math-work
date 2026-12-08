module
prelude
public import HeaderFixed
public import Init.Data.Rat.Lemmas
@[expose] public section
namespace WitegPruneArithmetic

namespace Ratio

def value (a : Ratio) : Rat := mkRat a.num a.den

theorem value_eqv {a b : Ratio} (apos : 0<a.den) (bpos : 0<b.den) (h : a.eqv b = true) :
    a.value = b.value := by
  apply (Rat.mkRat_eq_iff (Nat.ne_of_gt apos) (Nat.ne_of_gt bpos)).mpr
  have eq : a.num*b.den = b.num*a.den := beq_iff_eq.mp h
  simpa only [Int.natCast_mul] using congrArg (fun x : Nat => (x:Int)) eq

theorem value_mul (a b : Ratio) : (a.mul b).value = a.value*b.value := by
  simp only [value,mul,Rat.mkRat_mul_mkRat,Int.natCast_mul]
end Ratio

def terminalProduct (L : Nat) (terms : List Nat) (start : Rat) : Rat :=
  terms.foldl (fun a p => if L≤p then a*(ceiling p).value else a) start

def floorProduct (floors : List (Nat × Nat)) (start : Rat) : Rat :=
  floors.foldl (fun a qf => a*(ceiling qf.2).value) start

theorem term_val (L : Nat) (terms : List Nat) (start : Ratio) :
    (terms.foldl (fun a p => if L≤p then a.mul (ceiling p) else a) start).value =
    terminalProduct L terms start.value := by
  induction terms generalizing start with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : L≤p
    · simpa only [List.foldl_cons,terminalProduct,if_pos h,Ratio.value_mul] using
        (ih (start.mul (ceiling p)))
    · simpa only [List.foldl_cons,terminalProduct,if_neg h] using ih start

theorem floor_val (fs : List (Nat × Nat)) (start : Ratio) :
    (capFromFloors start fs).value = floorProduct fs start.value := by
  induction fs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simpa only [capFromFloors,floorProduct,List.foldl_cons,Ratio.value_mul] using
      (ih (start.mul (ceiling x.2)))

theorem term_den {L : Nat} {terms : List Nat} {a : Ratio} (ha : 0<a.den)
    (h : ∀ p ∈ terms, 1<p) :
    0 < (terms.foldl (fun a p => if L≤p then a.mul (ceiling p) else a) a).den := by
  induction terms generalizing a with
  | nil => exact ha
  | cons p ps ih =>
    simp only [List.foldl_cons]
    apply ih _ (fun t ht => h t (List.Mem.tail _ ht))
    by_cases lo : L≤p
    · rw [if_pos lo]
      exact Nat.mul_pos ha (Nat.sub_pos_of_lt (h p (List.Mem.head _)))
    · simpa only [if_neg lo] using ha

/-- Unfold the stored rational upper cap into its full product at the exact
header, including the independently checked cached base-and-omitted price. -/
theorem block_value {h : Header} {levels : List Level} {l : Level}
    (header : checkHeader h = true) (ok : levels.all (checkLevel h) = true)
    (hl : l ∈ levels) (b : Block) :
    (blockCap l b).value =
      floorProduct b.floors (terminalProduct (2^l.exponent) h.terminals h.baseTail.value) := by
  obtain ⟨p,x⟩ := price_eqv ok hl
  obtain ⟨hb,terms,_⟩ := header_positive header
  have den := term_den (L:=2^l.exponent) (a:=h.baseTail)
    (of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2)
    (fun t ht => of_decide_eq_true (List.all_eq_true.mp terms t ht))
  have price := Ratio.value_eqv (of_decide_eq_true (Bool.and_eq_true_iff.mp p).2) den x
  rw [show blockCap l b = capFromFloors l.price b.floors from rfl,floor_val,price]
  exact congrArg (floorProduct b.floors) (term_val _ _ _)

theorem runtime_value {h : Header} (hd : 0<h.baseTail.den)
    (pd : 0<(runtimeFixedPrice h).den) (same : h.baseTail.eqv (runtimeFixedPrice h) = true) :
    h.baseTail.value =
      mkRat (runtimeConfig h).base.num (runtimeConfig h).base.den *
      mkRat (runtimeConfig h).tailCap.num (runtimeConfig h).tailCap.den := by
  rw [Ratio.value_eqv hd pd same]
  simp only [runtimeFixedPrice,Ratio.value,Rat.mkRat_mul_mkRat,Int.natCast_mul]

#print axioms block_value
#print axioms runtime_value
end WitegPruneArithmetic
