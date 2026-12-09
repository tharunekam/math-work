import SixPinRuleCore
import Init.Data.Nat.Bitwise.Lemmas

namespace Erdos132.SixPinRules

def pack5 : List Nat → Nat
  | [] => 0
  | x::xs => x+5*pack5 xs

private theorem pack5_injective {a b : List Nat}
    (len : a.length=b.length) (smallA : ∀x∈a,x<5) (smallB : ∀x∈b,x<5)
    (equal : pack5 a=pack5 b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have hx:=smallA x (by simp)
      have hy:=smallB y (by simp)
      have en : x+5*pack5 xs=y+5*pack5 ys := equal
      have hd : x=y := by omega
      have tl : pack5 xs=pack5 ys := by omega
      subst y
      exact congrArg (List.cons x) (ih (by simpa using len) (fun z hz=>smallA z (by simp [hz]))
        (fun z hz=>smallB z (by simp [hz])) tl)

def pins (mask : Nat) : List Nat := (List.range 6).filter (mask.testBit ·)
def project (mask raw : Nat) : Nat := pack5 ((pins mask).map (spoke raw))

theorem matching_of_key (r : Rule) {raw : Nat} (h : project r.mask raw=project r.mask r.pad) :
    r.matches raw=true := by
  have bounded (z : Nat) : ∀a∈(pins r.mask).map (spoke z),a<5 := by
    intro a ha
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp ha
    exact Nat.mod_lt _ (by decide)
  have same := pack5_injective (by simp : ((pins r.mask).map (spoke raw)).length=
      ((pins r.mask).map (spoke r.pad)).length) (bounded raw) (bounded r.pad) h
  apply List.all_eq_true.mpr
  intro i hi
  cases active : r.mask.testBit i with
  | false => simp
  | true =>
    have equal:=List.map_inj_left.mp same i (List.mem_filter.mpr ⟨hi,active⟩)
    simp [equal]

def keyBits : List Nat → Nat
  | [] => 0
  | n::ns => 2^n ||| keyBits ns

theorem in_keys {keys : List Nat} {j : Nat} (h : (keyBits keys).testBit j=true) : j∈keys := by
  induction keys with
  | nil => simp [keyBits] at h
  | cons n ns ih =>
    rw [keyBits,Nat.testBit_or,Nat.testBit_two_pow] at h
    rcases Bool.or_eq_true_iff.mp h with e|tail
    · exact List.mem_cons.mpr (Or.inl (of_decide_eq_true e).symm)
    · exact List.mem_cons_of_mem _ (ih tail)

structure Column where
  mask : Nat
  bits : Nat
  rules : List Rule

def Column.hits (g : Column) (raw : Nat) : Bool := g.bits.testBit (project g.mask raw)
def Column.valid (g : Column) (base : Nat) : Bool :=
  decide (g.bits=keyBits (g.rules.map fun r=>project r.mask r.pad)) &&
    g.rules.all (fun r=>decide (r.mask=g.mask ∧ 0<r.palette) && r.valid base)

theorem Column.witness {g : Column} {base raw : Nat} (good : g.valid base=true)
    (hit : g.hits raw=true) : ∃r∈g.rules,0<r.palette ∧ r.valid base=true ∧ r.matches raw=true := by
  obtain ⟨eq,certified⟩:=Bool.and_eq_true_iff.mp good
  have lookup : g.bits.testBit (project g.mask raw)=true := hit
  rw [of_decide_eq_true eq] at lookup
  obtain ⟨r,member,key⟩:=List.mem_map.mp (in_keys lookup)
  obtain ⟨details,checked⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp certified r member)
  obtain ⟨mask,positive⟩:=of_decide_eq_true details
  refine ⟨r,member,positive,checked,matching_of_key r ?_⟩
  simpa only [mask] using key.symm

structure SingleBank where
  base : Nat
  baseHues : List Nat
  accepted : List Nat
  columns : List Column

def SingleBank.eligible (b : SingleBank) (raw : Nat) : Bool :=
  let labels:=b.baseHues ++ (List.range 6).map (spoke raw)
  (List.range 5).all fun c=>decide (0<labels.count c ∧ labels.count c≤13)

def SingleBank.covers (b : SingleBank) (raw : Nat) : Bool :=
  !(b.eligible raw) || (b.accepted.contains raw || b.columns.any (fun g=>g.hits raw))

def SingleBank.exhausts (b : SingleBank) : Bool := (List.range 15625).all b.covers
def SingleBank.valid (b : SingleBank) : Bool := b.columns.all (fun g=>g.valid b.base)

theorem SingleBank.classifies {b : SingleBank} (ok : b.valid=true) (all : b.exhausts=true)
    {raw : Nat} (small : raw<15625) (possible : b.eligible raw=true) :
    raw∈b.accepted ∨ ∃g∈b.columns,∃r∈g.rules,0<r.palette ∧ r.valid b.base=true ∧ r.matches raw=true := by
  have tested:=List.all_eq_true.mp all raw (List.mem_range.mpr small)
  have choices : (b.accepted.contains raw || b.columns.any (fun g=>g.hits raw)) = true := by
    simpa only [SingleBank.covers,possible,Bool.not_true,Bool.false_or] using tested
  rcases Bool.or_eq_true_iff.mp choices with known|banned
  · exact Or.inl (List.contains_iff_mem.mp known)
  · obtain ⟨g,hg,h⟩:=List.any_eq_true.mp banned
    obtain ⟨r,hr,p,v,m⟩:=Column.witness (g:=g) (List.all_eq_true.mp ok g hg) h
    exact Or.inr ⟨g,hg,r,hr,p,v,m⟩

end Erdos132.SixPinRules
#print axioms Erdos132.SixPinRules.matching_of_key
#print axioms Erdos132.SixPinRules.Column.witness
#print axioms Erdos132.SixPinRules.SingleBank.classifies
