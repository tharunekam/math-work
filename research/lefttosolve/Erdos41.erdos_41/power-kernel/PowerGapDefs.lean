module
prelude
public import Init

@[expose] public section
namespace Erdos41.PowerGapTable

def numerator : Nat := 5315
def denominator : Nat := 6973568802
def horizon : Nat := 22

def partialOK (d : Nat) (s : Int) : Bool :=
  decide (2*numerator*3^d ≤ denominator*s.natAbs)

def far (k d e : Nat) (s : Int) : Bool :=
  decide (2*k*2^e ≤ s.natAbs*3^(e-d))

def extend (s : Int) (d e : Nat) (plus : Bool) : Int :=
  s*(3^(e-d) : Nat) + if plus then ((2^e : Nat) : Int) else -((2^e : Nat) : Int)

def table : Nat → Nat → Int → Bool
  | 0,d,s => partialOK d s
  | k+1,d,s => partialOK d s && decide (d≤horizon) && far (k+1) d horizon s &&
      (List.range (horizon-d)).all (fun gap =>
        let e := d+gap
        far (k+1) d e s || [false,true].all (fun plus =>
          let v := extend s d e plus
          decide (v=0) || table k e v))


/-- Test the arithmetic and child labels at a single table node. -/
def envelope (k d : Nat) (s : Int) (children : List (Nat × Int)) : Bool :=
  partialOK d s && decide (d≤horizon) && far (k+1) d horizon s &&
    (List.range (horizon-d)).all (fun gap =>
      let e := d+gap
      far (k+1) d e s || [false,true].all (fun plus =>
        let v := extend s d e plus
        decide (v=0) || decide ((e,v)∈children)))

theorem combine (k d : Nat) (s : Int) (children : List (Nat × Int))
    (checked : envelope k d s children=true)
    (next : ∀ a∈children, table k a.1 a.2=true) :
    table (k+1) d s=true := by
  simp only [envelope,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at checked
  simp only [table,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨checked.1,?_⟩
  intro gap hg
  rcases checked.2 gap hg with enough|both
  · exact Or.inl enough
  · right
    intro sign hs
    rcases both sign hs with bad|child
    · exact Or.inl bad
    · exact Or.inr (next _ child)

end Erdos41.PowerGapTable
#print axioms Erdos41.PowerGapTable.combine
