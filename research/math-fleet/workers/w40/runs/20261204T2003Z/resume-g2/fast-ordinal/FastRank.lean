import FastRows
namespace W40FastRank
open W40GuardedRows W40PairCheck W40Coloring W40Rules W40MaskSolver W40Atoms

def lookup (t i : Nat) := (t >>> (12*i)) &&& 4095
def triple (a b c : Nat) := lookup 0x23023023022f22c22621c20d1f81dc1b818b1541120c4069 a + c - lookup 0x1001001101301601a01f02502c03403d04705205e06b079 b
def pair (a b : Nat) := lookup 0x7807707507206e06906305c05404b04103602a01d00f000 a + (b-a-1)
def fast : Atom → Nat
  | .inl (a,b,c) => triple a.val b.val c.val
  | .inr (k,a,b) => 560 + 4*pair a.val b.val + (match k.val with | 3 => 0 | 2 => 1 | 1 => 2 | 4 => 3 | _ => 0)

private def triplesAt (a : Fin 16) := (List.finRange 16).all fun b => (List.finRange 16).all fun c =>
  decide (a<b → b<c → triple a.val b.val c.val = W40NumericSearch.tripleRank a.val b.val c.val)
set_option maxRecDepth 100000 in
private theorem triples_ok : ∀ a : Fin 16, triplesAt a = true := by decide +kernel
private theorem pairs_ok : ∀ a b : Fin 16, pair a.val b.val = W40NumericSearch.pairRank a.val b.val := by decide +kernel

theorem agreement {a : Atom} (ha : ordered a = true) : fast a = index a := by
  rcases a with ⟨a,b,c⟩|⟨k,a,b⟩
  · obtain ⟨ab,bc⟩ := of_decide_eq_true ha
    exact (of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp (triples_ok a) b (List.mem_finRange _)) c (List.mem_finRange _))) ab bc
  · simp only [fast,index,W40NumericSearch.dense,W40NumericSearch.aux,pairs_ok]
    rfl

def encodeFast : List Lit → Nat
  | [] => 0
  | l::ls => (1 <<< (2*fast l.1+l.2.toNat)) ||| encodeFast ls

theorem encode_eq (ls : List Lit) (valid : ls.all (fun l => ordered l.1) = true) :
    encodeFast ls = encode ls := by
  induction ls with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    simp only [encodeFast,encode,address,agreement valid.1,ih valid.2]
end W40FastRank
#print axioms W40FastRank.encode_eq
