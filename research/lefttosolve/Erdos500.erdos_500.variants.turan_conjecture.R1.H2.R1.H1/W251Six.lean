import Mathlib

/-! # A finite certificate for the forbidden four-vertex configurations

The twenty bits are in lexicographic order on triples of vertices 0 through 5.
Each four-set excludes the five assignments with zero or three edges. -/

namespace W251Six

def quads : List (ℕ × ℕ × ℕ × ℕ) := [
    (0, 1, 2, 3),
    (0, 1, 2, 4),
    (0, 1, 2, 5),
    (0, 1, 3, 4),
    (0, 1, 3, 5),
    (0, 1, 4, 5),
    (0, 2, 3, 4),
    (0, 2, 3, 5),
    (0, 2, 4, 5),
    (0, 3, 4, 5),
    (1, 2, 3, 4),
    (1, 2, 3, 5),
    (1, 2, 4, 5),
    (1, 3, 4, 5),
    (2, 3, 4, 5)]

/-- For each quadruple, the four corresponding indices in the triple list. -/
def quadrupleIndices : List (ℕ × ℕ × ℕ × ℕ) := [
    (0, 1, 4, 10),
    (0, 2, 5, 11),
    (0, 3, 6, 12),
    (1, 2, 7, 13),
    (1, 3, 8, 14),
    (2, 3, 9, 15),
    (4, 5, 7, 16),
    (4, 6, 8, 17),
    (5, 6, 9, 18),
    (7, 8, 9, 19),
    (10, 11, 13, 16),
    (10, 12, 14, 17),
    (11, 12, 15, 18),
    (13, 14, 15, 19),
    (16, 17, 18, 19)]

def bit (m i : ℕ) : ℕ := (m >>> i) &&& 1

/-- Every set of four vertices contains one, two, or four edges. -/
def admissible (m : ℕ) : Bool :=
  quadrupleIndices.all fun (i,j,k,l) =>
    let count := bit m i + bit m j + bit m k + bit m l
    count != 0 && count != 3

/-- Least masks of the 34 isomorphism classes in Table 1. -/
def representatives : List ℕ := [76983, 76984, 76991, 77000, 77006, 77128, 77132, 77640, 78031, 78157, 78262, 78593, 78595, 78612, 78613, 78665, 81151, 81261, 81335, 81336, 81353, 81683, 81684, 81688, 81737, 88662, 88770, 119631, 228863, 229047, 229048, 241500, 242467, 1048575]

/-- Each row lists the old vertices in the order of their new labels. -/
def permutations : List (List ℕ) := [
    [0, 1, 5, 2, 3, 4],
    [0, 1, 4, 2, 3, 5],
    [0, 3, 1, 4, 2, 5],
    [1, 0, 2, 3, 4, 5],
    [0, 3, 1, 2, 5, 4],
    [0, 2, 1, 4, 3, 5],
    [2, 1, 0, 5, 4, 3],
    [0, 2, 1, 3, 4, 5],
    [0, 2, 1, 3, 5, 4],
    [1, 3, 4, 0, 5, 2],
    [1, 0, 3, 2, 4, 5],
    [1, 0, 4, 2, 3, 5],
    [3, 0, 2, 1, 5, 4],
    [0, 1, 2, 4, 3, 5],
    [0, 1, 3, 2, 4, 5],
    [1, 4, 0, 2, 5, 3],
    [1, 2, 3, 0, 5, 4]]

/-- The action on the twenty edge coordinates induced by each permutation. -/
def bitPermutations : List (List ℕ) := [
    [3, 0, 1, 2, 6, 8, 9, 4, 5, 7, 12, 14, 15, 10, 11, 13, 17, 18, 19, 16],
    [2, 0, 1, 3, 5, 7, 9, 4, 6, 8, 11, 13, 15, 10, 12, 14, 16, 18, 19, 17],
    [1, 7, 4, 8, 2, 0, 3, 5, 9, 6, 13, 10, 14, 16, 19, 17, 11, 15, 12, 18],
    [0, 1, 2, 3, 10, 11, 12, 13, 14, 15, 4, 5, 6, 7, 8, 9, 16, 17, 18, 19],
    [1, 4, 8, 7, 0, 3, 2, 6, 5, 9, 10, 14, 13, 17, 16, 19, 12, 11, 15, 18],
    [0, 5, 4, 6, 2, 1, 3, 7, 9, 8, 11, 10, 12, 16, 18, 17, 13, 15, 14, 19],
    [0, 12, 11, 10, 6, 5, 4, 18, 17, 16, 3, 2, 1, 15, 14, 13, 9, 8, 7, 19],
    [0, 4, 5, 6, 1, 2, 3, 7, 8, 9, 10, 11, 12, 16, 17, 18, 13, 14, 15, 19],
    [0, 4, 6, 5, 1, 3, 2, 8, 7, 9, 10, 12, 11, 17, 16, 18, 14, 13, 15, 19],
    [13, 1, 14, 10, 2, 15, 11, 3, 0, 12, 7, 19, 16, 8, 4, 17, 9, 5, 18, 6],
    [1, 0, 2, 3, 10, 13, 14, 11, 12, 15, 4, 7, 8, 5, 6, 9, 16, 17, 19, 18],
    [2, 0, 1, 3, 11, 13, 15, 10, 12, 14, 5, 7, 9, 4, 6, 8, 16, 18, 19, 17],
    [4, 1, 8, 7, 10, 17, 16, 14, 13, 19, 0, 6, 5, 3, 2, 9, 12, 11, 18, 15],
    [0, 2, 1, 3, 5, 4, 6, 7, 9, 8, 11, 10, 12, 13, 15, 14, 16, 18, 17, 19],
    [1, 0, 2, 3, 4, 7, 8, 5, 6, 9, 10, 13, 14, 11, 12, 15, 16, 17, 19, 18],
    [2, 11, 15, 13, 0, 3, 1, 12, 10, 14, 5, 9, 7, 18, 16, 19, 6, 4, 8, 17],
    [10, 0, 12, 11, 1, 14, 13, 3, 2, 15, 4, 17, 16, 6, 5, 18, 8, 7, 19, 9]]

/-- Pull the bits of an edge mask back along a list of source coordinates. -/
def relabel (m : ℕ) : List ℕ → ℕ
  | [] => 0
  | i :: rest => (if m.testBit i then 1 else 0) + 2 * relabel m rest

def tripleCodes : List ℕ := [7, 11, 19, 35, 13, 21, 37, 25, 41, 49, 14, 22, 38, 26, 42, 50, 28, 44, 52, 56]

def triples : List (ℕ × ℕ × ℕ) := [
    (0, 1, 2),
    (0, 1, 3),
    (0, 1, 4),
    (0, 1, 5),
    (0, 2, 3),
    (0, 2, 4),
    (0, 2, 5),
    (0, 3, 4),
    (0, 3, 5),
    (0, 4, 5),
    (1, 2, 3),
    (1, 2, 4),
    (1, 2, 5),
    (1, 3, 4),
    (1, 3, 5),
    (1, 4, 5),
    (2, 3, 4),
    (2, 3, 5),
    (2, 4, 5),
    (3, 4, 5)]

def tripleCode (a b c : ℕ) : ℕ := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)

def edgeIndex (a b c : ℕ) : ℕ := tripleCodes.idxOf (tripleCode a b c)

def edge (m a b c : ℕ) : ℕ := bit m (edgeIndex a b c)

theorem quadruple_indices_spec :
    quads.map (fun (a,b,c,d) =>
      (edgeIndex a b c, edgeIndex a b d, edgeIndex a c d, edgeIndex b c d)) = quadrupleIndices := by
  decide +kernel

/-- A vertex relabeling acts on edges by relabeling the three vertices. -/
def inducedBits (p : List ℕ) : List ℕ :=
  triples.map fun (a,b,c) => edgeIndex p[a]! p[b]! p[c]!

theorem actions_are_induced :
    permutations.all (fun p => decide (p.Perm (List.range 6))) = true ∧
      permutations.map inducedBits = bitPermutations := by decide +kernel

def accepted (m : ℕ) : Bool :=
  !admissible m || !(bitPermutations.all (fun p => decide (m ≤ relabel m p))) ||
    representatives.contains m

/-- Balanced interval subdivision bounds the depth of the checking recursion. -/
def checkInterval : ℕ → ℕ → Bool
  | 0, start => accepted start
  | depth+1, start => checkInterval depth start &&
      checkInterval depth (start + 2^depth)

end W251Six
