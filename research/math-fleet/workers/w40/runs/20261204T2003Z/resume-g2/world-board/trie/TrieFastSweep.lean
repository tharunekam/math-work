import TrieUpdate

namespace W40TrieFastSweep
open W40PackedBoard

theorem subset_iff_same (incoming current : Nat) :
    incoming &&& current = incoming ↔ current ||| incoming = current := by
  constructor <;> intro eq <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have h := congrArg (fun n : Nat => n.testBit i) eq <;>
    simp only [Nat.testBit_or,Nat.testBit_and] at h ⊢ <;>
    cases e : current.testBit i <;> cases f : incoming.testBit i <;> simp_all

def putOnce (b : Board) (l : Lit) (bits : Nat) : Board :=
  if bits = 0 then b else
    match W40TrieUpdate.updateAux bits (key l+1) b.bits (key l) with
    | none => b
    | some t => ⟨b.width,t⟩

theorem putOnce_eq (b : Board) (l : Lit) (bits : Nat) : putOnce b l bits = put b l bits := by
  by_cases h : bits = 0
  · simp [put,putOnce,h]
  · rw [putOnce,put,if_neg h,if_neg h,W40TrieUpdate.spec _ _ _ _ (Nat.lt_succ_self _)]
    by_cases eq : bits &&& col b l = bits
    · have yes := (subset_iff_same bits (col b l)).mp eq
      change W40MaskTrie.get b.bits (key l) ||| bits = W40MaskTrie.get b.bits (key l) at yes
      simp [eq,yes]
    · have no : ¬ (col b l ||| bits) = col b l := fun h => eq ((subset_iff_same _ _).mpr h)
      change ¬ (W40MaskTrie.get b.bits (key l) ||| bits) = W40MaskTrie.get b.bits (key l) at no
      simp [eq,no,W40MaskTrie.add,h,W40MaskTrie.alter]

private theorem swapAnd (a b c : Nat) : a &&& (b &&& c) = b &&& (a &&& c) := by
  rw [← Nat.and_assoc,Nat.and_comm a b,Nat.and_assoc]

def propagate (b : Board) (u : Nat) (c : List Lit) : Board :=
  match c with
  | [x] => putOnce b x u
  | [x,y] =>
    let f := col b (neg x)
    let g := col b (neg y)
    putOnce (putOnce b x (g &&& u)) y (f &&& u)
  | [x,y,z] =>
    let f := col b (neg x)
    let g := col b (neg y)
    let h := col b (neg z)
    putOnce (putOnce (putOnce b x (g &&& h &&& u)) y (f &&& h &&& u)) z (f &&& g &&& u)
  | [x,y,z,w] =>
    let f := col b (neg x)
    let g := col b (neg y)
    let h := col b (neg z)
    let k := col b (neg w)
    let fg := f &&& g &&& u
    let hk := h &&& k &&& u
    putOnce (putOnce (putOnce (putOnce b x (g &&& hk)) y (f &&& hk)) z (fg &&& k)) w (fg &&& h)
  | other => visit b u [] other b

theorem propagate_eq (b : Board) (u : Nat) (c : List Lit) : propagate b u c = visit b u [] c b := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, _ | ⟨v, tail⟩⟩⟩⟩⟩ <;>
    simp [propagate,visit,intersectFalse,putOnce_eq,Nat.and_assoc,Nat.and_comm,swapAnd]

def sweepFast (rows : List (List Lit)) (mask : Nat) (b : Board) : Board :=
  rows.foldl (fun acc c => propagate acc mask c) b

theorem sweepFast_eq (rows : List (List Lit)) (mask : Nat) (b : Board) :
    sweepFast rows mask b = sweep rows mask b := by
  unfold sweepFast sweep
  simp only [propagate_eq]

end W40TrieFastSweep
#print axioms W40TrieFastSweep.sweepFast_eq
