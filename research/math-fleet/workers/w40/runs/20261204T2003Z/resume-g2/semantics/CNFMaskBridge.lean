import Std.Sat.CNF
import MaskPropagation

namespace W40CNFMasks

theorem satisfying_literal {v : Nat → Bool} {f : Std.Sat.CNF Nat}
    (hf : Std.Sat.CNF.Sat v f) :
    ∀ c ∈ f.clauses.toList, ∃ l ∈ c, v l.1 = l.2 := by
  intro c hc
  have hall : f.clauses.all (Std.Sat.CNF.Clause.eval v) = true := hf
  have hcl := (Array.all_eq_true_iff_forall_mem.mp hall) c (Array.mem_toList_iff.mp hc)
  obtain ⟨⟨k,b⟩,hm,he⟩ := List.any_eq_true.mp hcl
  exact ⟨(k,b),hm,by simpa using he⟩

def index (l : Nat × Bool) := 2 * l.1 + if l.2 then 1 else 0

def mask : Std.Sat.CNF.Clause Nat → Nat
  | [] => 0
  | l :: cs => 2 ^ index l ||| mask cs

theorem testBit_mask_of_mem {c : Std.Sat.CNF.Clause Nat} {l : Nat × Bool}
    (hm : l ∈ c) : (mask c).testBit (index l) = true := by
  induction c with
  | nil => simp at hm
  | cons hd tl ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · simp [mask, Nat.testBit_two_pow]
    · simp [mask, ih h]

theorem holds_index (v : Nat → Bool) (l : Nat × Bool) (h : v l.1 = l.2) :
    W40Mask.Holds v (index l) := by
  rcases l with ⟨k,b⟩
  have hd : (2*k+1)/2 = k := by omega
  cases b <;> simp_all [W40Mask.Holds, index, Nat.mul_comm 2 k]

def masks (f : Std.Sat.CNF Nat) := f.clauses.toList.map mask

theorem formulaSat_of_sat {v : Nat → Bool} {f : Std.Sat.CNF Nat}
    (hv : Std.Sat.CNF.Sat v f) : W40Mask.FormulaSat v (masks f) := by
  intro m hm
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
  obtain ⟨l,hl,hs⟩ := satisfying_literal hv c hc
  exact ⟨index l,testBit_mask_of_mem hl,holds_index v l hs⟩

end W40CNFMasks

#print axioms W40CNFMasks.satisfying_literal
#print axioms W40CNFMasks.formulaSat_of_sat
