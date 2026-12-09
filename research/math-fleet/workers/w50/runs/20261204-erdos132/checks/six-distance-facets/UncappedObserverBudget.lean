module
prelude
public import UncappedObserverRegistration
public import UncappedFrequencyBudget
public import Init.Data.List.Count
public import Init.Data.List.Nat.Sum
public import Init.Omega
@[expose] public section
set_option maxHeartbeats 0
namespace Erdos132.UncappedObserverRegistration
open Erdos132.UncappedFrequencyBudget (Counts exhausted)
open Erdos132.UncappedSevenFinish (rays)

def countKey (f : Counts) : Nat := f 0+64*(f 1+64*(f 2+64*(f 3+64*f 4)))
def census (xs : List Nat) : Counts := fun i=>xs.count i.val
def ofFive (a b c d e : Nat) (i : Fin 5) :=
  if i.val=0 then a else if i.val=1 then b else if i.val=2 then c else if i.val=3 then d else e

theorem mass_eq (xs : List Nat) (small : ∀a∈xs,a<5) : massKey xs=countKey (census xs) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have tail:=ih (fun i h=>small i (List.mem_cons_of_mem _ h))
    have lo:=small a (by simp)
    have which : a=0 ∨ a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
    rcases which with rfl|rfl|rfl|rfl|rfl <;>
      simp [massKey,countKey,census,List.count_cons,show (0 : Fin 5).val=0 from rfl,show (1 : Fin 5).val=1 from rfl,show (2 : Fin 5).val=2 from rfl,show (3 : Fin 5).val=3 from rfl,show (4 : Fin 5).val=4 from rfl] at tail ⊢ <;> omega

theorem countKey_unique {f g : Counts} (smallF : ∀ i,f i<64) (smallG : ∀ i,g i<64)
    (same : countKey f=countKey g) : f=g := by
  have splitDigit {a b x y : Nat} (ha : a<64) (hb : b<64) (eq : a+64*x=b+64*y) :
      a=b ∧ x=y := by omega
  obtain ⟨h0,s0⟩:=splitDigit (smallF 0) (smallG 0) same
  obtain ⟨h1,s1⟩:=splitDigit (smallF 1) (smallG 1) s0
  obtain ⟨h2,s2⟩:=splitDigit (smallF 2) (smallG 2) s1
  obtain ⟨h3,h4⟩:=splitDigit (smallF 3) (smallG 3) s2
  funext i
  have which : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl <;> assumption

def Settled (key : Nat) : Prop :=
  ∃f : Counts, (∀ i,f i<64) ∧ countKey f=key ∧ exhausted f 10=true

def Index.KeysHave {α : Type} (P : Nat→Prop) : Index α→Prop
  | .empty => True
  | .node key _ l r => P key ∧ Index.KeysHave P l ∧ Index.KeysHave P r

theorem Index.KeysHave.at_key {α : Type} {P : Nat→Prop} (tree : Index α)
    (good : tree.KeysHave P) {key : Nat} {v : α} (h : tree.find key=some v) : P key := by
  induction tree with
  | empty => cases h
  | node k val l r il ir =>
    unfold Index.find at h
    split at h
    · rename_i same
      cases same
      exact good.1
    · split at h
      · exact il good.2.1 h
      · exact ir good.2.2 h

def raysCorrect (b : Bank) : Bool :=
  b.stars.all fun s=>decide ((b.rayMass.find s).getD 0=massKey (rays s))

def partialHues (base : List Nat) (a v w ab ac bc : Nat) :=
  base++rays a++rays v++rays w++[ab,ac,bc]

theorem mass_append (xs ys : List Nat) : massKey (xs++ys)=massKey xs+massKey ys := by
  simp [massKey,List.sum_append]

theorem physical_mass {b : Bank} (base : List Nat) (old : b.baseMass=massKey base)
    (stars : raysCorrect b=true) (a v w ab ac bc : Nat)
    (av : a∈b.stars) (vv : v∈b.stars) (wv : w∈b.stars) :
    projectedMass b a v w ab ac bc=massKey (partialHues base a v w ab ac bc) := by
  have get (s : Nat) (h : s∈b.stars) :
      (b.rayMass.find s).getD 0=massKey (rays s) := of_decide_eq_true (List.all_eq_true.mp stars s h)
  simp only [partialHues,mass_append,projectedMass,old,get a av,get v vv,get w wv]
  change _= _+(64^ab+(64^ac+(64^bc+0)))
  omega

theorem paid_exhausted {b : Bank} (green : b.histograms.KeysHave Settled) (a v w ab ac bc : Nat)
    (yes : paid b a v w ab ac bc=true) (xs : List Nat) (small : ∀a∈xs,a<5) (length : xs.length<64)
    (identity : projectedMass b a v w ab ac bc=massKey xs) : exhausted (census xs) 10=true := by
  cases found : b.histograms.find (projectedMass b a v w ab ac bc) with
  | none => simp [paid,found] at yes
  | some value =>
    obtain ⟨f,bounded,pack,done⟩:=Index.KeysHave.at_key _ green found
    have digits (i : Fin 5) : census xs i<64 := Nat.lt_of_le_of_lt (List.count_le_length (a:=i.val) (l:=xs)) length
    have same:=countKey_unique bounded digits (pack.trans (identity.trans (mass_eq xs small)))
    exact same ▸ done

end Erdos132.UncappedObserverRegistration
#print axioms Erdos132.UncappedObserverRegistration.paid_exhausted
end
