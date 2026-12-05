import C00PrimitiveGuard
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

namespace VegaCyclicFibres
open VegaC00Primitive
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev Record := Nat × Nat

def maximal : List Record := [
  (127,141400),
  (254,6865600),
  (319,67250264),
  (506,73974272),
  (607,10328),
  (799,67119192),
  (919,73408600),
  (981,73932864),
  (1143,3221364824),
  (1270,5116032),
  (1653,3489800256),
  (1822,3506455232),
  (1850,3506586112),
  (1942,2617249920),
  (2546,25791696896),
  (3028,26361466880),
  (3314,25774919680),
  (3691,29259596288),
  (3693,29259596352),
  (3883,29276373504),
  (3885,29276373568),
  (3988,26361204736),
  (4587,206232388096),
  (4589,206232388160),
  (5067,206232355328),
  (5069,206232355392),
  (5364,208307064832),
  (5748,208441282560),
  (5938,208775712768),
  (6034,208775680000),
  (6627,223412256768),
  (6892,163750150144),
  (7075,223814385664),
  (7116,163800416256),
  (7408,227635986432),
  (7523,225553448960),
  (7632,227669442560),
  (7788,166967181312),
  (7856,228038115328),
  (7971,225955577856),
  (8012,167017447424),
  (8080,228071571456)]

def label (r : Record) (i : Nat) : Nat := ((r.2 / 8^i) % 8) % 5

def cycleTest (r : Record) (i j : Nat) : Bool :=
  decide ((label r i + 1)%5 = label r j ∨ (label r j + 1)%5 = label r i)

def verified (r : Record) : Bool :=
  every 13 (fun i => every 13 (fun j =>
    either (no (both (bit r.1 i) (bit r.1 j))) (equalBool (edge i j) (cycleTest r i j))))

private theorem row0 : verified (127,141400) = true := rfl
private theorem row1 : verified (254,6865600) = true := rfl
private theorem row2 : verified (319,67250264) = true := rfl
private theorem row3 : verified (506,73974272) = true := rfl
private theorem row4 : verified (607,10328) = true := rfl
private theorem row5 : verified (799,67119192) = true := rfl
private theorem row6 : verified (919,73408600) = true := rfl
private theorem row7 : verified (981,73932864) = true := rfl
private theorem row8 : verified (1143,3221364824) = true := rfl
private theorem row9 : verified (1270,5116032) = true := rfl
private theorem row10 : verified (1653,3489800256) = true := rfl
private theorem row11 : verified (1822,3506455232) = true := rfl
private theorem row12 : verified (1850,3506586112) = true := rfl
private theorem row13 : verified (1942,2617249920) = true := rfl
private theorem row14 : verified (2546,25791696896) = true := rfl
private theorem row15 : verified (3028,26361466880) = true := rfl
private theorem row16 : verified (3314,25774919680) = true := rfl
private theorem row17 : verified (3691,29259596288) = true := rfl
private theorem row18 : verified (3693,29259596352) = true := rfl
private theorem row19 : verified (3883,29276373504) = true := rfl
private theorem row20 : verified (3885,29276373568) = true := rfl
private theorem row21 : verified (3988,26361204736) = true := rfl
private theorem row22 : verified (4587,206232388096) = true := rfl
private theorem row23 : verified (4589,206232388160) = true := rfl
private theorem row24 : verified (5067,206232355328) = true := rfl
private theorem row25 : verified (5069,206232355392) = true := rfl
private theorem row26 : verified (5364,208307064832) = true := rfl
private theorem row27 : verified (5748,208441282560) = true := rfl
private theorem row28 : verified (5938,208775712768) = true := rfl
private theorem row29 : verified (6034,208775680000) = true := rfl
private theorem row30 : verified (6627,223412256768) = true := rfl
private theorem row31 : verified (6892,163750150144) = true := rfl
private theorem row32 : verified (7075,223814385664) = true := rfl
private theorem row33 : verified (7116,163800416256) = true := rfl
private theorem row34 : verified (7408,227635986432) = true := rfl
private theorem row35 : verified (7523,225553448960) = true := rfl
private theorem row36 : verified (7632,227669442560) = true := rfl
private theorem row37 : verified (7788,166967181312) = true := rfl
private theorem row38 : verified (7856,228038115328) = true := rfl
private theorem row39 : verified (7971,225955577856) = true := rfl
private theorem row40 : verified (8012,167017447424) = true := rfl
private theorem row41 : verified (8080,228071571456) = true := rfl

theorem all_verified : maximal.all verified = true := by
  simp only [maximal,List.all_cons,List.all_nil,Bool.true_and,row0,row1,row2,row3,row4,row5,row6,row7,row8,row9,row10,row11,row12,row13,row14,row15,row16,row17,row18,row19,row20,row21,row22,row23,row24,row25,row26,row27,row28,row29,row30,row31,row32,row33,row34,row35,row36,row37,row38,row39,row40,row41]

private theorem all_at (n : Nat) (f : Nat → Bool) (h : every n f = true) :
    ∀ i, i<n → f i=true := by
  induction n with
  | zero => intro i hi; exact (Nat.not_lt_zero _ hi).elim
  | succ n ih =>
    have split {a b : Bool} (h : both a b = true) : a=true ∧ b=true := by
      cases a <;> cases b <;> simp_all [both]
    obtain ⟨h₁,h₂⟩ := split h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · exact ih h₁ i lt
    · simpa only [eq] using h₂

theorem edge_agreement {r : Record} (mem : r∈maximal) (i j : Fin 13)
    (hi : bit r.1 i.val = true) (hj : bit r.1 j.val = true) :
    edge i.val j.val = cycleTest r i.val j.val := by
  have checked := List.all_eq_true.mp all_verified r mem
  have row := all_at 13 _ checked i.val i.isLt
  have pair := all_at 13 _ row j.val j.isLt
  have same : equalBool (edge i.val j.val) (cycleTest r i.val j.val) = true := by
    simpa only [hi,hj,both,no,either] using pair
  cases a : edge i.val j.val <;> cases b : cycleTest r i.val j.val <;>
    simp_all [equalBool,no]

end
end VegaCyclicFibres
#print axioms VegaCyclicFibres.all_verified
#print axioms VegaCyclicFibres.edge_agreement
