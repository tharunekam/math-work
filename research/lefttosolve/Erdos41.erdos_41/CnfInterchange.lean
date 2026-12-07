module
prelude
public import Init.Classical
public import Init.Data.List.Lemmas
public import Init.RCases
public import Init.Omega

@[expose] public section
namespace Erdos41.CnfInterchange

/-- Chomsky normal form with natural digit terminals and arbitrary nonterminal type. -/
structure Grammar (ν : Type) where
  binary : List (ν × ν × ν)
  terminal : List (ν × Nat)

inductive Derives {ν : Type} (G : Grammar ν) : ν → List Nat → Prop where
  | leaf {x d} : (x,d)∈G.terminal → Derives G x [d]
  | join {x y z u v} : (x,y,z)∈G.binary → Derives G y u → Derives G z v →
      Derives G x (u++v)

theorem nonempty {ν : Type} {G : Grammar ν} {x w} (d : Derives G x w) : 0<w.length := by
  induction d with
  | leaf => exact Nat.zero_lt_succ _
  | join _ _ _ ih _ =>
    simp only [List.length_append]
    omega

/-- The nonterminal has a genuinely different accepted filling of this exact length. -/
def Active {ν : Type} (G : Grammar ν) (x : ν) (w : List Nat) : Prop :=
  ∃ z,Derives G x z ∧ z.length=w.length ∧ z≠w

def Rigid {ν : Type} (G : Grammar ν) (x : ν) (w : List Nat) : Prop :=
  ∀ z,Derives G x z → z.length=w.length → z=w

private theorem rigid_of_not_active {ν : Type} {G : Grammar ν} {x w}
    (inactive : ¬Active G x w) : Rigid G x w := by
  intro z hz len
  by_cases same : z=w
  · exact same
  · exact False.elim (inactive ⟨z,hz,len,same⟩)

inductive Stop {ν : Type} (G : Grammar ν) : ν → List Nat → Prop where
  | leaf {x d} : (x,d)∈G.terminal → Stop G x [d]
  | join {x y z u v} : (x,y,z)∈G.binary → Derives G y u → Derives G z v →
      Rigid G y u → Rigid G z v → Stop G x (u++v)

/-- Placing any filling of the same nonterminal and same length in this exterior
gives a complete accepted word of the root grammar. -/
def Plug {ν : Type} (G : Grammar ν) (root x : ν) (n : Nat) (pre suf : List Nat) : Prop :=
  ∀ z,Derives G x z → z.length=n → Derives G root ((pre++z)++suf)

def Certificate {ν : Type} (G : Grammar ν) (root : ν) (whole : List Nat) : Prop :=
  ∃ x pre inner suf,whole=(pre++inner)++suf ∧ Derives G x inner ∧ Active G x inner ∧
    Stop G x inner ∧ Plug G root x inner.length pre suf

private theorem descend {ν : Type} {G : Grammar ν} {x w} (d : Derives G x w) :
    ∀ (root : ν) (pre suf : List Nat), Plug G root x w.length pre suf → Active G x w →
      Certificate G root ((pre++w)++suf) := by
  classical
  induction d with
  | @leaf x k prod =>
    intro root pre suf plug active
    exact ⟨x,pre,[k],suf,rfl,.leaf prod,active,.leaf prod,plug⟩
  | @join x y z u v prod du dv ihu ihv =>
    intro root pre suf plug active
    by_cases left : Active G y u
    · have pass : Plug G root y u.length pre (v++suf) := by
        intro t dt lt
        have accepted := plug (t++v) (.join prod dt dv) (by simp only [List.length_append,lt])
        simpa only [List.append_assoc] using accepted
      simpa only [List.append_assoc] using ihu root pre (v++suf) pass left
    · by_cases right : Active G z v
      · have pass : Plug G root z v.length (pre++u) suf := by
          intro t dt lt
          have accepted := plug (u++t) (.join prod du dt) (by simp only [List.length_append,lt])
          simpa only [List.append_assoc] using accepted
        simpa only [List.append_assoc] using ihv root (pre++u) suf pass right
      · exact ⟨x,pre,u++v,suf,rfl,.join prod du dv,active,
          .join prod du dv (rigid_of_not_active left) (rigid_of_not_active right),plug⟩

/-- Every accepted word is unique at its root length, or has a substitutable
ambiguous occurrence with a fixed terminal or two individually determined children. -/
theorem classify {ν : Type} {G : Grammar ν} {root w} (d : Derives G root w) :
    Rigid G root w ∨ Certificate G root w := by
  classical
  by_cases a : Active G root w
  · right
    have here : Plug G root root w.length [] [] := by
      intro z dz _
      simpa only [List.nil_append,List.append_nil] using dz
    simpa only [List.nil_append,List.append_nil] using descend d root [] [] here a
  · exact Or.inl (rigid_of_not_active a)

end Erdos41.CnfInterchange
#print axioms Erdos41.CnfInterchange.nonempty
#print axioms Erdos41.CnfInterchange.classify
