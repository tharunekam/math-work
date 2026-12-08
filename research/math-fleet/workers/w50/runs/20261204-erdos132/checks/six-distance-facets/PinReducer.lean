import SixPinRuleCensus

namespace Erdos132.PinReducer
open Erdos132.PackedSubword (entry singles pairs)
open Erdos132.ReflectedPattern (digit)
open Erdos132.SixPinRules (Rule Column spoke pack5 keyBits in_keys)

def edgeHue (n base raw i j : Nat) : Nat :=
  if i=n then spoke raw j else if j=n then spoke raw i else digit n base i j

def active (n mask : Nat) : List Nat := (List.range n).filter (mask.testBit ·)
def key (n mask raw : Nat) : Nat := pack5 ((active n mask).map (spoke raw))

def conforms (n : Nat) (r : Rule) (raw : Nat) : Bool :=
  (List.range n).all fun i=>!r.mask.testBit i || decide (spoke raw i=spoke r.pad i)

def checkedRule (n base : Nat) (r : Rule) : Bool :=
  singles r.order (fun i=>decide (entry r.sites i<n+1)) &&
  (singles r.order (fun i=>decide (entry r.sites i=n) || r.mask.testBit (entry r.sites i)) &&
  (pairs r.order (fun i j=>decide (entry r.sites i≠entry r.sites j)) &&
  (singles r.palette (fun c=>decide (entry r.colors c<5)) &&
  (pairs r.palette (fun c d=>decide (entry r.colors c≠entry r.colors d)) &&
   pairs r.order (fun i j=>decide (edgeHue n base r.pad (entry r.sites i) (entry r.sites j)%5=
     entry r.colors (digit r.order r.word i j%r.palette)))))))

private theorem pack_unique {a b : List Nat} (len : a.length=b.length)
    (wa : ∀x∈a,x<5) (wb : ∀x∈b,x<5) (eq : pack5 a=pack5 b) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have hx:=wa x (by simp)
      have hy:=wb y (by simp)
      have digits : x+5*pack5 xs=y+5*pack5 ys := eq
      have same : x=y := by omega
      have tail : pack5 xs=pack5 ys := by omega
      exact congrArg₂ List.cons same (ih (by simpa using len)
        (fun c hc=>wa c (List.mem_cons_of_mem _ hc)) (fun c hc=>wb c (List.mem_cons_of_mem _ hc)) tail)

theorem same_key {n raw : Nat} (r : Rule) (eq : key n r.mask raw=key n r.mask r.pad) :
    conforms n r raw=true := by
  have bounded (t : Nat) : ∀c∈(active n r.mask).map (spoke t),c<5 := by
    intro c hc
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hc
    exact Nat.mod_lt _ (by decide)
  have same := pack_unique (by simp : ((active n r.mask).map (spoke raw)).length=
      ((active n r.mask).map (spoke r.pad)).length) (bounded raw) (bounded r.pad) eq
  apply List.all_eq_true.mpr
  intro i hi
  cases chosen : r.mask.testBit i with
  | false => simp [chosen]
  | true =>
    have h:=List.map_inj_left.mp same i (List.mem_filter.mpr ⟨hi,chosen⟩)
    simp [chosen,h]

theorem at_pin {n raw i : Nat} (r : Rule) (m : conforms n r raw=true) (bound : i<n)
    (chosen : r.mask.testBit i=true) : spoke raw i=spoke r.pad i := by
  have h:=List.all_eq_true.mp m i (List.mem_range.mpr bound)
  simpa only [chosen,Bool.not_true,Bool.false_or,decide_eq_true_eq] using h

def hit (n raw : Nat) (g : Column) : Bool := g.bits.testBit (key n g.mask raw)
def checkedColumn (n base : Nat) (g : Column) : Bool :=
  decide (g.bits=keyBits (g.rules.map fun r=>key n r.mask r.pad)) &&
  g.rules.all (fun r=>decide (r.mask=g.mask ∧ 0<r.palette) && checkedRule n base r)

theorem matching_rule {n raw base : Nat} {g : Column} (okay : checkedColumn n base g=true)
    (found : hit n raw g=true) : ∃r∈g.rules,0<r.palette ∧ checkedRule n base r=true ∧ conforms n r raw=true := by
  obtain ⟨bits,rows⟩:=Bool.and_eq_true_iff.mp okay
  have membership : g.bits.testBit (key n g.mask raw)=true := found
  rw [of_decide_eq_true bits] at membership
  obtain ⟨r,hr,eq⟩:=List.mem_map.mp (in_keys membership)
  obtain ⟨compatible,valid⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp rows r hr)
  obtain ⟨mask,positive⟩:=of_decide_eq_true compatible
  exact ⟨r,hr,positive,valid,same_key r (by simpa only [mask] using eq.symm)⟩

structure Bank where
  n : Nat
  base : Nat
  edges : List Nat
  kept : List Nat
  columns : List Column

def Bank.light (b : Bank) (s : Nat) : Bool :=
  let d:=b.edges++(List.range b.n).map (spoke s)
  (List.range 5).all (fun c=>decide (d.count c≤13))

def Bank.covers (b : Bank) (s : Nat) : Bool :=
  !b.light s || (b.kept.contains s || b.columns.any (hit b.n s))

def Bank.exhausts (b : Bank) : Bool := (List.range (5^b.n)).all b.covers
def Bank.checked (b : Bank) : Bool := b.columns.all (checkedColumn b.n b.base)

theorem alternatives {b : Bank} (good : b.checked=true) (covered : b.exhausts=true)
    {raw : Nat} (small : raw<5^b.n) (light : b.light raw=true) :
    raw∈b.kept ∨ ∃g∈b.columns,∃r∈g.rules,0<r.palette ∧ checkedRule b.n b.base r=true ∧ conforms b.n r raw=true := by
  have yes:=List.all_eq_true.mp covered raw (List.mem_range.mpr small)
  have choices : b.kept.contains raw || b.columns.any (hit b.n raw)=true := by
    simpa only [Bank.covers,light,Bool.not_true,Bool.false_or] using yes
  rcases Bool.or_eq_true_iff.mp choices with keep|no
  · exact Or.inl (List.contains_iff_mem.mp keep)
  · obtain ⟨g,hg,covers⟩:=List.any_eq_true.mp no
    exact Or.inr ⟨g,hg,matching_rule (List.all_eq_true.mp good g hg) covers⟩

end Erdos132.PinReducer
#print axioms Erdos132.PinReducer.same_key
#print axioms Erdos132.PinReducer.at_pin
#print axioms Erdos132.PinReducer.matching_rule
#print axioms Erdos132.PinReducer.alternatives
