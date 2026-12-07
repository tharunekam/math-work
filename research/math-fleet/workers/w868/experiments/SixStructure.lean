module
prelude
public import W868Draft.SixPatternsRUP
public import Init

@[expose] public section
namespace W868.SixStructure

open Std.Sat W868.UnitPropagation

abbrev V := Fin 6

def edge (x y : V) : Nat :=
  let lo := min x.val y.val
  let hi := max x.val y.val
  lo * (11 - lo) / 2 + hi - lo - 1

def colourDigit (n : Nat) (x : V) : Fin 3 := ⟨(n / (3^x.val)) % 3, Nat.mod_lt _ (by decide)⟩
def permDigit (n : Nat) (x : V) : V := ⟨(n / (6^x.val)) % 6, Nat.mod_lt _ (by decide)⟩

def quadEdges (a b c d : V) : List Nat := [edge a b,edge a c,edge a d,edge b c,edge b d,edge c d]
def wheelEdges (p : V → V) : List Nat :=
  [edge (p 0) (p 1),edge (p 0) (p 2),edge (p 0) (p 3),edge (p 0) (p 4),edge (p 0) (p 5),
   edge (p 1) (p 2),edge (p 2) (p 3),edge (p 3) (p 4),edge (p 4) (p 5),edge (p 5) (p 1)]

def Four (a : Nat → Bool) : Prop := ∃ x y z w : V, x<y ∧ y<z ∧ z<w ∧ ∀ i ∈ quadEdges x y z w, a i=true
def Coloured (a : Nat → Bool) : Prop := ∃ f : V → Fin 3, ∀ x y, x<y → a (edge x y)=true → f x ≠ f y
def Wheel (a : Nat → Bool) : Prop := ∃ p g : V → V, (∀ i, g (p i)=i) ∧ (∀ i, p (g i)=i) ∧ ∀ e ∈ wheelEdges p, a e=true

private theorem signed {a : Nat → Bool} {b : Bool} (es : List Nat)
    (h : (∀ e ∈ es, a e = !b) → False) :
    CNF.Clause.eval a (es.map fun i => (i,b)) = true := by
  cases he : CNF.Clause.eval a (es.map fun i => (i,b)) with
  | true => rfl
  | false =>
    exfalso
    apply h
    intro i hi
    have mem : (i,b) ∈ es.map (fun k => (k,b)) := List.mem_map.mpr ⟨i,hi,rfl⟩
    have bad := List.any_eq_false.mp he (i,b) mem
    cases b <;> cases ha : a i <;> simp_all

private theorem quadClause {a : Nat → Bool} (no : ¬ Four a) (es : List Nat)
    (x y z w : V) (lt : x<y ∧ y<z ∧ z<w) (covered : ∀ e ∈ quadEdges x y z w, e∈es) :
    CNF.Clause.eval a (es.map fun e => (e,false)) = true := by
  apply signed
  intro holds
  exact no ⟨x,y,z,w,lt.1,lt.2.1,lt.2.2,fun e he => holds e (covered e he)⟩

private theorem colorClause {a : Nat → Bool} (no : ¬ Coloured a) (es : List Nat) (code : Nat)
    (covered : ∀ x y : V, x<y → colourDigit code x = colourDigit code y → edge x y ∈ es) :
    CNF.Clause.eval a (es.map fun e => (e,true)) = true := by
  apply signed
  intro holds
  apply no
  refine ⟨colourDigit code, ?_⟩
  intro x y lt ok same
  exact Bool.false_ne_true ((holds _ (covered x y lt same)).symm.trans ok)

private theorem wheelClause {a : Nat → Bool} (no : ¬ Wheel a) (es : List Nat) (code inv : Nat)
    (bij : (∀ i, permDigit inv (permDigit code i)=i) ∧ (∀ i, permDigit code (permDigit inv i)=i))
    (covered : ∀ e ∈ wheelEdges (permDigit code), e∈es) :
    CNF.Clause.eval a (es.map fun e => (e,false)) = true := by
  apply signed
  intro holds
  exact no ⟨permDigit code,permDigit inv,bij.1,bij.2,fun e he => holds e (covered e he)⟩

/-- Every labelled simple graph on six vertices contains a four-clique, admits
three colours, or contains a spanning five-wheel. Bits 0 through 14 are its
unordered pairs in lexicographic order. -/
theorem classify (a : Nat → Bool) : Four a ∨ Coloured a ∨ Wheel a := by
  rcases Classical.em (Four a) with four | four
  · exact Or.inl four
  rcases Classical.em (Coloured a) with colour | colour
  · exact Or.inr (Or.inl colour)
  rcases Classical.em (Wheel a) with wheel | wheel
  · exact Or.inr (Or.inr wheel)
  exfalso
  apply W868.SixPatternsRUP.no_assignment a
  · exact quadClause four [0, 1, 2, 5, 6, 9] 0 1 2 3 (by decide) (by decide)
  · exact quadClause four [0, 1, 3, 5, 7, 10] 0 1 2 4 (by decide) (by decide)
  · exact quadClause four [0, 1, 4, 5, 8, 11] 0 1 2 5 (by decide) (by decide)
  · exact quadClause four [0, 2, 3, 6, 7, 12] 0 1 3 4 (by decide) (by decide)
  · exact quadClause four [0, 2, 4, 6, 8, 13] 0 1 3 5 (by decide) (by decide)
  · exact quadClause four [0, 3, 4, 7, 8, 14] 0 1 4 5 (by decide) (by decide)
  · exact quadClause four [1, 2, 3, 9, 10, 12] 0 2 3 4 (by decide) (by decide)
  · exact quadClause four [1, 2, 4, 9, 11, 13] 0 2 3 5 (by decide) (by decide)
  · exact quadClause four [1, 3, 4, 10, 11, 14] 0 2 4 5 (by decide) (by decide)
  · exact quadClause four [2, 3, 4, 12, 13, 14] 0 3 4 5 (by decide) (by decide)
  · exact quadClause four [5, 6, 7, 9, 10, 12] 1 2 3 4 (by decide) (by decide)
  · exact quadClause four [5, 6, 8, 9, 11, 13] 1 2 3 5 (by decide) (by decide)
  · exact quadClause four [5, 7, 8, 10, 11, 14] 1 2 4 5 (by decide) (by decide)
  · exact quadClause four [6, 7, 8, 12, 13, 14] 1 3 4 5 (by decide) (by decide)
  · exact quadClause four [9, 10, 11, 12, 13, 14] 2 3 4 5 (by decide) (by decide)
  · exact colorClause colour [0, 1, 2, 5, 6, 9] 567 (by decide)
  · exact colorClause colour [0, 1, 3, 5, 7, 10] 513 (by decide)
  · exact colorClause colour [0, 1, 5, 12] 594 (by decide)
  · exact colorClause colour [0, 1, 4, 5, 8, 11] 189 (by decide)
  · exact colorClause colour [0, 1, 5, 13] 432 (by decide)
  · exact colorClause colour [0, 1, 5, 14] 675 (by decide)
  · exact colorClause colour [0, 2, 3, 6, 7, 12] 495 (by decide)
  · exact colorClause colour [0, 2, 6, 10] 576 (by decide)
  · exact colorClause colour [0, 2, 4, 6, 8, 13] 171 (by decide)
  · exact colorClause colour [0, 2, 6, 11] 414 (by decide)
  · exact colorClause colour [0, 2, 6, 14] 657 (by decide)
  · exact colorClause colour [0, 3, 7, 9] 522 (by decide)
  · exact colorClause colour [0, 9, 10, 12] 603 (by decide)
  · exact colorClause colour [0, 4, 8, 9] 198 (by decide)
  · exact colorClause colour [0, 9, 11, 13] 441 (by decide)
  · exact colorClause colour [0, 9, 14] 684 (by decide)
  · exact colorClause colour [0, 3, 4, 7, 8, 14] 63 (by decide)
  · exact colorClause colour [0, 3, 7, 11] 306 (by decide)
  · exact colorClause colour [0, 3, 7, 13] 549 (by decide)
  · exact colorClause colour [0, 4, 8, 10] 144 (by decide)
  · exact colorClause colour [0, 10, 11, 14] 387 (by decide)
  · exact colorClause colour [0, 10, 13] 630 (by decide)
  · exact colorClause colour [0, 4, 8, 12] 225 (by decide)
  · exact colorClause colour [0, 11, 12] 468 (by decide)
  · exact colorClause colour [0, 12, 13, 14] 711 (by decide)
  · exact colorClause colour [1, 2, 3, 9, 10, 12] 489 (by decide)
  · exact colorClause colour [1, 2, 7, 9] 570 (by decide)
  · exact colorClause colour [1, 2, 4, 9, 11, 13] 165 (by decide)
  · exact colorClause colour [1, 2, 8, 9] 408 (by decide)
  · exact colorClause colour [1, 2, 9, 14] 651 (by decide)
  · exact colorClause colour [1, 3, 6, 10] 516 (by decide)
  · exact colorClause colour [1, 6, 7, 12] 597 (by decide)
  · exact colorClause colour [1, 4, 6, 11] 192 (by decide)
  · exact colorClause colour [1, 6, 8, 13] 435 (by decide)
  · exact colorClause colour [1, 6, 14] 678 (by decide)
  · exact colorClause colour [1, 3, 4, 10, 11, 14] 57 (by decide)
  · exact colorClause colour [1, 3, 8, 10] 300 (by decide)
  · exact colorClause colour [1, 3, 10, 13] 543 (by decide)
  · exact colorClause colour [1, 4, 7, 11] 138 (by decide)
  · exact colorClause colour [1, 7, 8, 14] 381 (by decide)
  · exact colorClause colour [1, 7, 13] 624 (by decide)
  · exact colorClause colour [1, 4, 11, 12] 219 (by decide)
  · exact colorClause colour [1, 8, 12] 462 (by decide)
  · exact colorClause colour [1, 12, 13, 14] 705 (by decide)
  · exact colorClause colour [2, 3, 5, 12] 498 (by decide)
  · exact colorClause colour [2, 5, 7, 10] 579 (by decide)
  · exact colorClause colour [2, 4, 5, 13] 174 (by decide)
  · exact colorClause colour [2, 5, 8, 11] 417 (by decide)
  · exact colorClause colour [2, 5, 14] 660 (by decide)
  · exact colorClause colour [3, 5, 6, 9] 525 (by decide)
  · exact colorClause colour [5, 6, 7, 9, 10, 12] 606 (by decide)
  · exact colorClause colour [4, 5, 6, 9] 201 (by decide)
  · exact colorClause colour [5, 6, 8, 9, 11, 13] 444 (by decide)
  · exact colorClause colour [5, 6, 9, 14] 687 (by decide)
  · exact colorClause colour [3, 4, 5, 14] 66 (by decide)
  · exact colorClause colour [3, 5, 8, 11] 309 (by decide)
  · exact colorClause colour [3, 5, 13] 552 (by decide)
  · exact colorClause colour [4, 5, 7, 10] 147 (by decide)
  · exact colorClause colour [5, 7, 8, 10, 11, 14] 390 (by decide)
  · exact colorClause colour [5, 7, 10, 13] 633 (by decide)
  · exact colorClause colour [4, 5, 12] 228 (by decide)
  · exact colorClause colour [5, 8, 11, 12] 471 (by decide)
  · exact colorClause colour [5, 12, 13, 14] 714 (by decide)
  · exact colorClause colour [2, 3, 4, 12, 13, 14] 21 (by decide)
  · exact colorClause colour [2, 3, 8, 12] 264 (by decide)
  · exact colorClause colour [2, 3, 11, 12] 507 (by decide)
  · exact colorClause colour [2, 4, 7, 13] 102 (by decide)
  · exact colorClause colour [2, 7, 8, 14] 345 (by decide)
  · exact colorClause colour [2, 7, 11] 588 (by decide)
  · exact colorClause colour [2, 4, 10, 13] 183 (by decide)
  · exact colorClause colour [2, 8, 10] 426 (by decide)
  · exact colorClause colour [2, 10, 11, 14] 669 (by decide)
  · exact colorClause colour [3, 4, 6, 14] 48 (by decide)
  · exact colorClause colour [3, 6, 8, 13] 291 (by decide)
  · exact colorClause colour [3, 6, 11] 534 (by decide)
  · exact colorClause colour [4, 6, 7, 12] 129 (by decide)
  · exact colorClause colour [6, 7, 8, 12, 13, 14] 372 (by decide)
  · exact colorClause colour [6, 7, 11, 12] 615 (by decide)
  · exact colorClause colour [4, 6, 10] 210 (by decide)
  · exact colorClause colour [6, 8, 10, 13] 453 (by decide)
  · exact colorClause colour [6, 10, 11, 14] 696 (by decide)
  · exact colorClause colour [3, 4, 9, 14] 75 (by decide)
  · exact colorClause colour [3, 8, 9] 318 (by decide)
  · exact colorClause colour [3, 9, 11, 13] 561 (by decide)
  · exact colorClause colour [4, 7, 9] 156 (by decide)
  · exact colorClause colour [7, 8, 9, 14] 399 (by decide)
  · exact colorClause colour [7, 9, 11, 13] 642 (by decide)
  · exact colorClause colour [4, 9, 10, 12] 237 (by decide)
  · exact colorClause colour [8, 9, 10, 12] 480 (by decide)
  · exact colorClause colour [9, 10, 11, 12, 13, 14] 723 (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 5, 8, 9, 12, 14] 44790 44790 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 5, 7, 9, 13, 14] 38310 38310 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 5, 8, 10, 12, 13] 43710 43710 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 5, 6, 10, 13, 14] 30750 36150 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 5, 7, 11, 12, 13] 36150 30750 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 5, 6, 11, 12, 14] 29670 29670 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 6, 8, 9, 10, 14] 44610 44610 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 6, 7, 9, 11, 14] 38130 38130 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 6, 8, 10, 11, 12] 42450 43350 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 6, 7, 10, 11, 13] 34890 30390 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 7, 8, 9, 10, 13] 43350 42450 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 3, 4, 7, 8, 9, 11, 12] 42270 42270 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 4, 5, 6, 7, 8, 9, 12, 14] 44785 44785 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 3, 5, 6, 7, 8, 9, 13, 14] 38305 38305 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 4, 5, 6, 7, 8, 10, 12, 13] 43705 43705 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 5, 6, 7, 8, 10, 13, 14] 30745 36145 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 3, 5, 6, 7, 8, 11, 12, 13] 36145 30745 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 5, 6, 7, 8, 11, 12, 14] 29665 29665 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 4, 5, 6, 7, 8, 9, 10, 14] 44605 44605 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 3, 5, 6, 7, 8, 9, 11, 14] 38125 38125 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 4, 5, 6, 7, 8, 10, 11, 12] 42445 43345 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 3, 5, 6, 7, 8, 10, 11, 13] 34885 30385 (by decide) (by decide)
  · exact wheelClause wheel [0, 3, 4, 5, 6, 7, 8, 9, 10, 13] 43345 42445 (by decide) (by decide)
  · exact wheelClause wheel [0, 3, 4, 5, 6, 7, 8, 9, 11, 12] 42265 42265 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 4, 5, 6, 9, 10, 11, 12, 14] 44750 44725 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 3, 5, 6, 9, 10, 11, 13, 14] 38270 38245 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 4, 5, 7, 9, 10, 11, 12, 13] 43670 43645 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 5, 7, 9, 10, 11, 13, 14] 30710 36085 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 3, 5, 8, 9, 10, 11, 12, 13] 36110 30685 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 5, 8, 9, 10, 11, 12, 14] 29630 29605 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 4, 5, 6, 7, 9, 10, 11, 14] 44390 44515 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 3, 5, 6, 8, 9, 10, 11, 14] 37910 38035 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 4, 5, 7, 8, 9, 10, 11, 12] 41150 43225 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 3, 5, 7, 8, 9, 10, 11, 13] 33590 30265 (by decide) (by decide)
  · exact wheelClause wheel [1, 3, 4, 5, 6, 7, 9, 10, 11, 13] 43130 42355 (by decide) (by decide)
  · exact wheelClause wheel [1, 3, 4, 5, 6, 8, 9, 10, 11, 12] 40970 42145 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 4, 5, 6, 9, 10, 12, 13, 14] 44535 44185 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 3, 5, 6, 9, 11, 12, 13, 14] 38055 37705 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 4, 6, 7, 9, 10, 11, 12, 13] 42375 42925 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 6, 7, 9, 11, 12, 13, 14] 22935 35185 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 3, 6, 8, 9, 10, 11, 12, 13] 34815 29965 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 2, 6, 8, 9, 10, 12, 13, 14] 21855 28705 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 4, 5, 6, 7, 9, 12, 13, 14] 44355 44155 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 3, 5, 6, 8, 9, 12, 13, 14] 37875 37675 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 4, 6, 7, 8, 9, 10, 12, 13] 41115 42865 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 3, 6, 7, 8, 9, 11, 12, 13] 33555 29905 (by decide) (by decide)
  · exact wheelClause wheel [2, 3, 4, 5, 6, 7, 9, 11, 12, 13] 41835 41635 (by decide) (by decide)
  · exact wheelClause wheel [2, 3, 4, 5, 6, 8, 9, 10, 12, 13] 40755 41605 (by decide) (by decide)
  · exact wheelClause wheel [0, 3, 4, 5, 7, 9, 10, 12, 13, 14] 43240 39865 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 3, 5, 7, 10, 11, 12, 13, 14] 30280 32305 (by decide) (by decide)
  · exact wheelClause wheel [0, 3, 4, 6, 7, 9, 10, 11, 12, 14] 42160 39685 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 3, 6, 7, 10, 11, 12, 13, 14] 22720 31945 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 3, 7, 8, 9, 10, 11, 12, 14] 27040 24565 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 3, 7, 8, 9, 10, 12, 13, 14] 20560 24385 (by decide) (by decide)
  · exact wheelClause wheel [1, 3, 4, 5, 6, 7, 10, 12, 13, 14] 43060 39835 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 3, 5, 7, 8, 10, 12, 13, 14] 30100 32275 (by decide) (by decide)
  · exact wheelClause wheel [1, 3, 4, 6, 7, 8, 9, 10, 12, 14] 40900 39625 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 3, 6, 7, 8, 10, 11, 12, 14] 25780 24505 (by decide) (by decide)
  · exact wheelClause wheel [2, 3, 4, 5, 6, 7, 10, 11, 12, 14] 41800 39475 (by decide) (by decide)
  · exact wheelClause wheel [2, 3, 4, 5, 7, 8, 9, 10, 12, 14] 40720 39445 (by decide) (by decide)
  · exact wheelClause wheel [0, 3, 4, 5, 8, 9, 11, 12, 13, 14] 35465 7465 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 4, 5, 8, 10, 11, 12, 13, 14] 28985 6385 (by decide) (by decide)
  · exact wheelClause wheel [0, 3, 4, 6, 8, 9, 10, 11, 13, 14] 34385 7285 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 4, 6, 8, 10, 11, 12, 13, 14] 21425 6025 (by decide) (by decide)
  · exact wheelClause wheel [0, 2, 4, 7, 8, 9, 10, 11, 13, 14] 26825 5125 (by decide) (by decide)
  · exact wheelClause wheel [0, 1, 4, 7, 8, 9, 11, 12, 13, 14] 20345 4945 (by decide) (by decide)
  · exact wheelClause wheel [1, 3, 4, 5, 6, 8, 11, 12, 13, 14] 35285 7435 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 4, 5, 7, 8, 11, 12, 13, 14] 28805 6355 (by decide) (by decide)
  · exact wheelClause wheel [1, 3, 4, 6, 7, 8, 9, 11, 13, 14] 33125 7225 (by decide) (by decide)
  · exact wheelClause wheel [1, 2, 4, 6, 7, 8, 10, 11, 13, 14] 25565 5065 (by decide) (by decide)
  · exact wheelClause wheel [2, 3, 4, 5, 6, 8, 10, 11, 13, 14] 34025 7075 (by decide) (by decide)
  · exact wheelClause wheel [2, 3, 4, 5, 7, 8, 9, 11, 13, 14] 32945 7045 (by decide) (by decide)

end W868.SixStructure

#print axioms W868.SixStructure.classify
