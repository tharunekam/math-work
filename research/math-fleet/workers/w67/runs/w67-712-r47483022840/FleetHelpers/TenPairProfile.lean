prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.List.Pairwise
import Init.Data.List.Range

namespace FleetHelpers.TenPairProfile

def containsPair (pair triple : Nat) : Bool := (pair &&& triple) == pair

def countBits (m : Nat) : Nat :=
  ((List.range 10).filter (fun i => (m &&& 2^i) != 0)).length

def triples (m : Nat) : Bool := m < 1024 && countBits m == 3

def fours : List Nat := (List.range 1024).filter fun q => countBits q == 4

def faces (q : Nat) : List Nat :=
  ((List.range 10).filter fun i => (q &&& 2^i) != 0).map fun i => q - 2^i

def legal (edges : List Nat) : Bool :=
  decide edges.Nodup && edges.all triples &&
    fours.all (fun q => (faces q).any (fun t => !edges.contains t))

def strip (pair : Nat) (edges : List Nat) : List Nat :=
  edges.filter (fun t => !(containsPair pair t))

def degree (pair : Nat) (edges : List Nat) : Nat :=
  (edges.filter (containsPair pair)).length

theorem partition (pair : Nat) (edges : List Nat) :
    (strip pair edges).length + degree pair edges = edges.length := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    cases h : containsPair pair e <;>
      simp [strip, degree, h] at ih ⊢ <;> omega

theorem keepsLegal (p : Nat) (edges : List Nat) (h : legal edges = true) :
    legal (strip p edges) = true := by
  simp only [legal, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨nodup, triplesOk⟩, fourOk⟩ := h
  have nd : edges.Nodup := of_decide_eq_true nodup
  have sub : ∀ t ∈ strip p edges, t ∈ edges := by
    intro t ht
    exact (List.mem_filter.mp ht).1
  refine ⟨⟨decide_eq_true (nd.filter _), List.all_eq_true.mpr ?_⟩, List.all_eq_true.mpr ?_⟩
  · intro t ht
    exact List.all_eq_true.mp triplesOk t (sub t ht)
  · intro q hq
    obtain ⟨t, mem, absent⟩ := List.any_eq_true.mp (List.all_eq_true.mp fourOk q hq)
    refine List.any_eq_true.mpr ⟨t, mem, ?_⟩
    have he : t ∉ edges := by simpa using absent
    have hnew : t ∉ strip p edges := fun ht => he (sub t ht)
    simpa using hnew

theorem strippedUncovered (p : Nat) (edges : List Nat) :
    degree p (strip p edges) = 0 := by
  induction edges with
  | nil => rfl
  | cons e es ih =>
    cases h : containsPair p e <;> simp [degree, strip, h] at ih ⊢ <;> omega

/-- Any upper bound for this uncovered pair also bounds the number of edges
left after subtracting its ordinary codegree. -/
theorem pairBound (p bound : Nat) (edges : List Nat) (h : legal edges = true)
    (cap : ∀ G : List Nat, legal G = true → degree p G = 0 → G.length ≤ bound) :
    edges.length ≤ bound + degree p edges := by
  have small := cap (strip p edges) (keepsLegal p edges h) (strippedUncovered p edges)
  have parts := partition p edges
  omega

def base : List Nat := [25,26,28,41,42,44,49,50,52,67,69,70,73,74,76,81,82,84,97,98,100,131,133,134,137,138,140,145,146,148,161,162,164,193,259,261,262,265,266,268,273,274,276,289,290,292,328,336,352,392,400,416,448,515,517,518,521,522,524,529,530,532,545,546,548,584,592,608,648,656,672,704]

def edgeExample (c : Nat) : List Nat :=
  base ++ ([776,784,800] : List Nat).take c

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
/-- The same construction realizes the four sharp ten-point cases. The pair
{8,9} has mask 768; its first three possible common neighbours are 3,4,5. -/
theorem sharpExamples : ((List.range 4).all (fun c =>
    legal (edgeExample c) && (edgeExample c).length == 72+c && degree 768 (edgeExample c) == c)) = true := by
  decide +kernel

end FleetHelpers.TenPairProfile
