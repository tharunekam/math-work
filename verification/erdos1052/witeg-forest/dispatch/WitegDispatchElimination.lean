prelude
import WitegDispatchSound
import WitegVisitSound
import WitegSearchZero

namespace WitegDispatchElimination
open WitegForest WitegGenuineDispatch WitegTagCancellation WitegRefinedPrices



/-- A closed executable trace excludes the genuine registered root when its
mode-specific terminal estimate holds. An unresolved cutoff, depth limit or
failed tag allocation is recorded by the trace. -/
theorem excludes (mode : Mode) {w e z a f g : Nat} {stripped : Nat→Nat}
    (closed : (searchMode w e mode).unresolved=0) (hz : 2^e≤z)
    (ha : 128≤a) (hf : 32≤f) (hg : 2≤g)
    (residue : (makeConfig w e mode).residue=true → z%3=2)
    (endpoints : ∀{m d s ps}, (makeConfig w e mode).valid=true → d<m →
      Live (makeConfig w e mode) z m d stripped s ps →
      product (fun p => if stripped p=1 then cap (max 2 p) else 1) ps ≤
        Fraction.value (terminalCap (makeConfig w e mode) (lowerAt s))) :
    ¬∃ps, Live (makeConfig w e mode) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps := by
  let c := makeConfig w e mode
  let m := (2^a+1)*(w^f+1)*(z^g+1)
  let d := 2^a*w^f*z^g
  obtain ⟨ok,zero⟩ := valid_and_zero w e mode closed
  have hw := ((ConfigBudget.valid_iff w e mode).mp ok).1
  have strict (u v t : Nat) : u*v*t < (u+1)*(v+1)*(t+1) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right t (Nat.mul_le_mul (Nat.le_succ u) (Nat.le_succ v)))
      (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self t) (Nat.mul_pos (Nat.succ_pos u) (Nat.succ_pos v)))
  have dm : d<m := strict _ _ _
  have rep := actual_repeated_le_base mode (by omega : 0<w) hz ha hf hg
  exact WitegVisitSound.excludes c stripped dm hw hz residue
    (fun _ _ live => WitegDispatchSound.upper mode ok hz dm live (endpoints ok dm live) rep) (e+2) rootState zero

/-- The single finite row witness is the zero-unresolved result for the
ordinary executable trace. Every semantic premise of the traversal is proved. -/
theorem ordinary {w e z a f g : Nat} {stripped : Nat→Nat}
    (closed : (searchMode w e .ordinary).unresolved=0) (hz : 2^e≤z)
    (ha : 128≤a) (hf : 32≤f) (hg : 2≤g) :
    ¬∃ps, Live (makeConfig w e .ordinary) z ((2^a+1)*(w^f+1)*(z^g+1))
        (2^a*w^f*z^g) stripped rootState ps :=
  excludes .ordinary closed hz ha hf hg (by intro h; contradiction)
    (fun ok strict live => WitegOrdinaryTerminals.endpoints ok hz strict live)

#print axioms excludes
#print axioms ordinary
end WitegDispatchElimination
