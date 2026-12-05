import Cover
import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1_H1_R1

namespace W141

open Finset SimpleGraph

structure Advice where
  pivot : ℕ
  denials : List ℕ
  table : List (ℕ × ℕ)
  deriving Inhabited

def wordLen (w : ℕ) : ℕ := if 2 ^ 40 ≤ w then 8 else 4

def wordAt (w idx : ℕ) : ℕ := w / (32 ^ idx) % 32

def decodePath (w : ℕ) : List ℕ := (List.range (wordLen w)).map (wordAt w)

def firstId (w : ℕ) : ℕ := wordAt w 0

def lastId (w : ℕ) : ℕ := wordAt w (wordLen w - 1)

def Advice.blocks (r : Advice) : Blockers := r.denials.map fun w => (lastId w, decodePath w)

def cycleWitness (k : ℕ) (E : Edges) (w : ℕ) : Bool :=
  witnessed k E (firstId w) (lastId w) (decodePath w) && linked E (firstId w) (lastId w)

/-- All reachable names are below twenty. Enumerate them directly in the kernel. -/
def stateKey (B : Finset ℕ) : ℕ :=
  (List.range 20).foldl (fun acc i => if i ∈ B then acc + 2 ^ i else acc) 0

def lookupAction (r : Advice) (B : Finset ℕ) : ℕ :=
  ((r.table.find? (fun p => p.1 == stateKey B)).map Prod.snd).getD 0

abbrev Checker := ℕ → ℕ → Edges → Bool

def runAction (next : Checker) (r : Advice) (k : ℕ) (E : Edges) (B : Finset ℕ) : Bool :=
  let code := lookupAction r B
  let count := k + (4 - B.card)
  let edges := growEdges E r.pivot k B
  if code % 2 = 0 then next (code/2) count edges
  else cycleWitness count edges (code/2)

def stepOK (next : Checker) (r : Advice) (k : ℕ) (E : Edges) : Bool :=
  decide (r.pivot < k) &&
    r.blocks.all (fun b => witnessed k E r.pivot b.1 b.2) &&
    decide (∀ B ∈ oldChoices k E r.pivot r.blocks, runAction next r k E B = true)

def checkTree (db : ℕ → Advice) : ℕ → Checker
  | 0 => fun _ _ _ => false
  | n+1 => fun idx k E => stepOK (checkTree db n) (db idx) k E

theorem checkTree_sound {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (regular : ∀ v, G.degree v = 4) (limit : Fintype.card W ≤ 20)
    (h4 : ¬cycleGraph 4 ⊑ G) (h8 : ¬cycleGraph 8 ⊑ G) (db : ℕ → Advice) (fb : W) :
    ∀ (fuel idx k : ℕ) (E : Edges) (xs : List W), Realizes G xs fb k E →
      checkTree db fuel idx k E = true → False := by
  intro fuel
  induction fuel with
  | zero => simp [checkTree]
  | succ n ih =>
    intro idx k E xs h checked
    let r := db idx
    change stepOK (checkTree db n) r k E = true at checked
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
    obtain ⟨⟨hp, blockers⟩, every⟩ := checked
    let B := oldNeighborIds G xs fb (named xs fb r.pivot)
    have membership : B ∈ oldChoices k E r.pivot r.blocks :=
      oldChoices_complete G regular limit h4 h8 h hp r.blocks blockers
    have chosen := every B membership
    obtain ⟨ys, child, _⟩ := realize_growth G regular limit h hp
    change Realizes G (xs ++ ys) fb (k + (4-B.card)) (growEdges E r.pivot k B) at child
    let code := lookupAction r B
    let count := k + (4 - B.card)
    let edges := growEdges E r.pivot k B
    change (if code % 2 = 0 then checkTree db n (code / 2) count edges
      else cycleWitness count edges (code / 2)) = true at chosen
    by_cases even : code % 2 = 0
    · rw [if_pos even] at chosen
      exact ih _ _ _ _ child chosen
    · rw [if_neg even] at chosen
      simp only [cycleWitness, Bool.and_eq_true] at chosen
      exact witnessed_sound child h4 h8 chosen.1 (linked_sound child chosen.2)

theorem completeOfTree (db : ℕ → Advice) (fuel : ℕ) (checked : checkTree db fuel 0 1 [] = true) :
    OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1.H1 := by
  intro W G _ _ _ regular h4 lower upper
  by_contra h8
  obtain ⟨v⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have root : Realizes G [v] v 1 [] := ⟨rfl, by simp, by simp⟩
  exact checkTree_sound G regular upper h4 h8 db v fuel 0 1 [] [v] root checked

end W141
