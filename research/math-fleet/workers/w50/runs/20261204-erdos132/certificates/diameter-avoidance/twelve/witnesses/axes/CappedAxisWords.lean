module
prelude
public import CappedAxisMasks

@[expose] public section
namespace Erdos132.CappedAxisWords
open Erdos132.CappedSparseRows (Shape)
open Erdos132.CappedAxisMasks (pair bit)

def radix : Shape → Nat | .hex => 4 | .hept => 5
def offset : Shape → Nat | .hex => 1 | .hept => 0
def digit (c : Shape) (w i : Nat) := w / radix c ^ i % radix c + offset c

def active (c : Shape) (w : Nat) : Bool :=
  let values := ((List.range 7).map (digit c w)).eraseDups
  values.contains 4 && (decide (c = .hex) || decide (4 ≤ values.length))

def length : Shape → Nat | .hex => 15 | .hept => 21

def same (c : Shape) (w a : Nat) : Bool :=
  let u := pair c a
  digit c w u.1 == digit c w u.2

/-- An eligible physical observer with a repeated radius must respect this
relation for every second boundary chord. -/
def Mirrors (c : Shape) (w : Nat) : Prop :=
  ∀ a b, a < length c → b < length c → same c w a = true →
    same c w b = bit c a b

def bad (c : Shape) (w a b : Nat) : Bool :=
  decide (a < length c) && decide (b < length c) && same c w a &&
    !(same c w b == bit c a b)

theorem bad_impossible (c : Shape) (w a b : Nat) (mirror : Mirrors c w)
    (h : bad c w a b = true) : False := by
  simp only [bad, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,sameA⟩,different⟩ := h
  simp [mirror a b ha hb sameA] at different

def representatives : Shape → Array Nat
  | .hex => #[412, 413, 414, 415, 472, 473, 474, 475, 620, 621, 622, 623, 740, 741, 742, 743, 888, 889, 890, 891, 948, 949, 950, 951, 1191, 1268, 1269, 1270, 1271, 1419, 1484, 1485, 1486, 1487, 1660, 1661, 1662, 1663, 1683, 1896, 1897, 1898, 1899, 2000, 2001, 2002, 2003, 2296, 2297, 2298, 2299, 2492, 2493, 2494, 2495, 2764, 2765, 2766, 2767, 2964, 2965, 2966, 2967, 3040, 3041, 3042, 3043, 3560, 3561, 3562, 3563, 3796, 3797, 3798, 3799, 6648, 6649, 6650, 6651, 6876, 6877, 6878, 6879, 7140, 7141, 7142, 7143]
  | .hept => #[949, 1099, 1237, 1243, 1424, 1724, 1856, 1868, 2049, 2199, 2481, 2487, 2662, 2668, 2806, 2818, 2956, 2962, 3422, 3548, 3664, 3669, 3814, 3844, 3872, 3873, 4729, 4882, 4946, 5479, 5508, 5596, 5884, 5986, 6009, 6116, 6177, 6203, 6698, 6809, 6819, 7104, 7422, 7534, 7594, 7623, 8604, 8638, 8722, 8889, 8982, 9139, 9242, 9328, 9959, 9964, 10229, 10548, 10979, 11198, 11284, 11314, 12019, 12108, 12144, 12238, 13414, 13544, 13934, 14194, 14584, 14714, 20474, 20618, 20949, 21237, 21568, 21712, 22948, 23069, 23344, 23373, 24234, 24288, 24347, 24789, 24867, 24958, 26214, 26609, 26823, 27064, 27794, 27863, 29819, 30339]

def actions : Shape → Array (Array Nat)
  | .hex => #[#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 3, 2, 6, 5], #[0, 2, 1, 5, 4, 3, 6], #[0, 2, 4, 5, 1, 6, 3], #[0, 3, 5, 1, 6, 2, 4], #[0, 3, 6, 1, 5, 4, 2], #[0, 4, 1, 6, 2, 3, 5], #[0, 4, 2, 6, 1, 5, 3], #[0, 5, 3, 2, 6, 1, 4], #[0, 5, 6, 2, 3, 4, 1], #[0, 6, 3, 4, 5, 1, 2], #[0, 6, 5, 4, 3, 2, 1]]
  | .hept => #[#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 6, 5, 4, 3], #[1, 0, 3, 2, 4, 6, 5], #[1, 3, 0, 5, 6, 4, 2], #[2, 0, 6, 1, 5, 3, 4], #[2, 6, 0, 4, 3, 5, 1], #[3, 1, 5, 0, 6, 2, 4], #[3, 5, 1, 4, 2, 6, 0], #[4, 5, 6, 3, 0, 1, 2], #[4, 6, 5, 2, 1, 0, 3], #[5, 3, 4, 1, 2, 0, 6], #[5, 4, 3, 6, 0, 2, 1], #[6, 2, 4, 0, 3, 1, 5], #[6, 4, 2, 5, 1, 3, 0]]


def representative (c : Shape) (n : Nat) : Nat := (representatives c)[n]?.getD 0
def relabel (c : Shape) (g i : Nat) : Nat :=
  (((actions c)[g]?.getD #[])[i]?).getD i

def «matches» (c : Shape) (w index group : Nat) : Bool :=
  decide (index < (representatives c).size) && decide (group < (actions c).size) &&
  (List.range 7).all (fun i =>
    digit c w i == digit c (representative c index) (relabel c group i))

def checkHint (c : Shape) (w hint : Nat) : Bool :=
  if hint = 0 then !(active c w)
  else if hint < 442 then bad c w ((hint-1)/21) ((hint-1)%21)
  else «matches» c w ((hint-442)/16) ((hint-442)%16)

/-- Every checked active and physically consistent word is the exact image
of one of the remaining integral row-certificate words. -/
theorem classified (c : Shape) (w hint : Nat) (available : active c w = true)
    (mirror : Mirrors c w) (checked : checkHint c w hint = true) :
    ∃ index group, «matches» c w index group = true := by
  unfold checkHint at checked
  split at checked
  · simp [available] at checked
  · split at checked
    · exact (bad_impossible c w _ _ mirror checked).elim
    · exact ⟨_,_,checked⟩

theorem matches_spec (c : Shape) (w i g : Nat) (h : «matches» c w i g = true) :
    i < (representatives c).size ∧ g < (actions c).size ∧
    ∀ j, j < 7 → digit c w j = digit c (representative c i) (relabel c g j) := by
  simpa only [«matches»,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq,and_assoc] using h

end Erdos132.CappedAxisWords
#print axioms Erdos132.CappedAxisWords.classified
#print axioms Erdos132.CappedAxisWords.matches_spec
