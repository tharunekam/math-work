prelude
import OrdinaryRulerGap
import Arc123Arithmetic
import Init.Data.List.Range
import Init.Data.List.Pairwise
import Init.Data.List.Lemmas
import Init.Data.Int.Pow

namespace Erdos39.OrdinaryFamily

open OrdinaryRulerGap
open Arc123Arithmetic (quota)

def modulus (j : Nat) : Nat := if j≤28 then 67 else 3067

def start : Nat → Nat
  | 23 => 0
  | 24 => 5
  | 25 => 12
  | 26 => 20
  | 27 => 31
  | 28 => 45
  | 29 => 0
  | 30 => 25
  | 31 => 57
  | 32 => 100
  | 33 => 157
  | 34 => 233
  | 35 => 335
  | 36 => 471
  | 37 => 653
  | 38 => 897
  | 39 => 1225
  | 40 => 1667
  | 41 => 2262
  | _ => 0

def finish (j : Nat) := start j+quota j-1
def width (j : Nat) := if j≤28 then 2413 else 4918589

def placed (j i : Nat) := 2^j + (mark (modulus j) i-mark (modulus j) (start j))
def points (j : Nat) := (List.range' (start j) (quota j)).map (placed j)

private def rows := List.range' 23 19

private theorem in_rows {j : Nat} (hl : 23≤j) (hh : j<42) : j∈rows :=
  List.mem_range'.mpr ⟨j-23,by omega,by omega⟩

private def Valid (j : Nat) : Prop :=
  0<quota j ∧ finish j<modulus j ∧ width j<2^j ∧
  mark (modulus j) (finish j)-mark (modulus j) (start j)≤width j

private instance (j : Nat) : Decidable (Valid j) := by unfold Valid; infer_instance

private theorem valid {j : Nat} (hl : 23≤j) (hh : j<42) : Valid j := by
  have good : rows.all (fun j => decide (Valid j))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp good j (in_rows hl hh))

private theorem separated {j k : Nat} (jl : 23≤j) (jh : j<42)
    (kl : 23≤k) (kh : k<42) (hord : j<k) (he : modulus j=modulus k) :
    finish j<start k := by
  let test := fun i v => decide (i<v → modulus i=modulus v → finish i<start v)
  have good : rows.all (fun i => rows.all (test i))=true := by decide
  have hi := List.all_eq_true.mp good j (in_rows jl jh)
  exact (of_decide_eq_true (List.all_eq_true.mp hi k (in_rows kl kh))) hord he

private theorem prime (j : Nat) : PrimeOrderKernel.PrimeDivisors (modulus j) := by
  by_cases h : j≤28
  · simpa [modulus,h] using PrefixPrimes.ordinary67
  · simpa [modulus,h] using PrefixPrimes.ordinary3067

private theorem min_prime (j : Nat) : 29<modulus j := by
  by_cases h : j≤28 <;> simp [modulus,h]

private theorem placed_increases (j : Nat) {i r : Nat} (hs : start j≤i) (hr : i<r) :
    placed j i<placed j r := by
  have hp := min_prime j
  have h₁ := mono (p:=modulus j) (by omega) hs
  have h₂ := gap (p:=modulus j) (by omega) hr
  unfold placed
  omega

private theorem mapped_range_distinct (f : Nat → Nat) (s n : Nat)
    (hinc : ∀ i r, s≤i → i<r → f i<f r) :
    ((List.range' s n).map f).Nodup := by
  induction n generalizing s with
  | zero => simp [List.range']
  | succ n ih =>
    rw [List.range'_succ, List.map_cons, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨i,hi,he⟩ := List.mem_map.mp h
      obtain ⟨t,_,ht⟩ := List.mem_range'.mp hi
      have := hinc s i (by omega) (by omega)
      omega
    · exact ih (s+1) (fun i r hi hr => hinc i r (by omega) hr)

private theorem member {j x : Nat} (hx : x∈points j) :
    ∃ i, start j≤i ∧ i≤finish j ∧ x=placed j i := by
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hx
  obtain ⟨t,ht,hs⟩ := List.mem_range'.mp hi
  exact ⟨i,by omega,by unfold finish; omega,he.symm⟩

theorem row_spec {j : Nat} (hl : 23≤j) (hh : j<42) :
    (points j).Nodup ∧ (points j).length=quota j ∧
    ∀ x∈points j, 2^j≤x ∧ x<2^(j+1) ∧ x≤2^j+width j := by
  refine ⟨mapped_range_distinct _ _ _ (fun i r hs hr => placed_increases j hs hr),
    by simp only [points,List.length_map,List.length_range'], ?_⟩
  intro x hx
  obtain ⟨i,hs,he,rfl⟩ := member hx
  obtain ⟨_,_,hw,hspan⟩ := valid hl hh
  have hp := min_prime j
  have lo := mono (p:=modulus j) (by omega) hs
  have upper := mono (p:=modulus j) (by omega) he
  unfold placed
  rw [Nat.pow_succ]
  omega

private theorem gap_origin {j a b : Nat} (ha : a∈points j) (hb : b∈points j) (hab : a<b) :
    ∃ i k, start j≤i ∧ i≤finish j ∧ start j≤k ∧ k≤finish j ∧ i<k ∧
      a=placed j i ∧ b=placed j k ∧ b-a=mark (modulus j) k-mark (modulus j) i := by
  obtain ⟨i,hs,he,ha'⟩ := member ha
  obtain ⟨k,kt,ke,hb'⟩ := member hb
  have hp := min_prime j
  have hsi := mono (p:=modulus j) (by omega) hs
  have hsk := mono (p:=modulus j) (by omega) kt
  have rel : mark (modulus j) i<mark (modulus j) k := by
    unfold placed at ha' hb'; omega
  have hik : i<k := by
    by_cases h : k≤i
    · have := mono (p:=modulus j) (by omega) h; omega
    · omega
  refine ⟨i,k,hs,he,kt,ke,hik,ha',hb',?_⟩
  unfold placed at ha' hb'; omega

theorem gap_bounds {j a b : Nat} (hl : 23≤j) (hh : j<42)
    (ha : a∈points j) (hb : b∈points j) (hab : a<b) :
    modulus j<b-a ∧ b-a≤width j := by
  obtain ⟨i,k,_,_,_,_,hik,_,_,hg⟩ := gap_origin ha hb hab
  have hp := min_prime j
  have hinc := gap (p:=modulus j) (by omega) hik
  have hlo := ((row_spec hl hh).2.2 a ha).1
  have hhi := ((row_spec hl hh).2.2 b hb).2.2
  omega

theorem clears_seed {j a b : Nat} (hl : 23≤j) (hh : j<42)
    (ha : a∈points j) (hb : b∈points j) (hab : a<b) : 29<b-a := by
  have := (gap_bounds hl hh ha hb hab).1
  have := min_prime j
  omega

theorem diameter {j a b : Nat} (hl : 23≤j) (hh : j<42)
    (ha : a∈points j) (hb : b∈points j) : b-a≤4918589 := by
  have hlo := ((row_spec hl hh).2.2 a ha).1
  have hhi := ((row_spec hl hh).2.2 b hb).2.2
  by_cases h : j≤28 <;> simp only [width,h,if_true,if_false] at hhi <;> omega

/-- Across all nineteen ordinary runs a positive difference identifies the
scale and its two actual marks. -/
theorem gap_unique {j k a b d e : Nat} (jl : 23≤j) (jh : j<42) (kl : 23≤k) (kh : k<42)
    (ha : a∈points j) (hb : b∈points j) (hd : d∈points k) (he : e∈points k)
    (hab : a<b) (hde : d<e) (hs : b-a=e-d) : j=k ∧ a=d ∧ b=e := by
  have bounds₁ := gap_bounds jl jh ha hb hab
  have bounds₂ := gap_bounds kl kh hd he hde
  have hq : modulus j=modulus k := by
    by_cases h : j≤28 <;> by_cases g : k≤28 <;>
      simp only [modulus,width,h,g,if_true,if_false] at bounds₁ bounds₂ ⊢ <;> omega
  obtain ⟨i,r,si,ei,sr,er,hir,ha',hb',g₁⟩ := gap_origin ha hb hab
  obtain ⟨u,v,su,eu,sv,ev,huv,hd',he',g₂⟩ := gap_origin hd he hde
  have hp := min_prime j
  have hjp := (valid jl jh).2.1
  have hkp := (valid kl kh).2.1
  rw [←hq] at g₂ hkp
  obtain ⟨hrv,hiu⟩ := unique (prime j) (by omega) (by omega : r<modulus j)
    (by omega : i<modulus j) (by omega : u<modulus j)
    hir huv (by omega)
  have hjk : j=k := by
    by_cases h : j<k
    · have := separated jl jh kl kh h hq; omega
    · by_cases h' : k<j
      · have := separated kl kh jl jh h' hq.symm; omega
      · omega
  subst k
  subst u
  subst v
  exact ⟨rfl,ha'.trans hd'.symm,hb'.trans he'.symm⟩

end Erdos39.OrdinaryFamily
