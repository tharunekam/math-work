import Init
namespace SierpinskiFused
structure Group where
  m : Nat
  mask : Nat
def groups : List Group := []
def groupHit (k : Nat) (g : Group) := g.mask.testBit (k % g.m)
end SierpinskiFused
structure BasisPattern where
  q : Nat
  mask : Nat
def compatible (e : BasisPattern) (g : SierpinskiFused.Group) : Bool :=
  decide (0<g.m ∧ e.q=g.m) && (List.range g.m).all (fun u =>
    e.mask.testBit ((278460*u+1)%e.q) || g.mask.testBit u)

private theorem complement_sound {e : BasisPattern} {n : Nat} (base : n%278460=1)
    (supports : SierpinskiFused.groups.any (compatible e)=true)
    (missing : ¬SierpinskiFused.groups.any (SierpinskiFused.groupHit (n/278460))=true) :
    e.mask.testBit (n%e.q)=true := by
  obtain ⟨g,mem,ok⟩ := List.any_eq_true.mp supports
  obtain ⟨dims,table⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨gm,eqm⟩ : 0<g.m ∧ e.q=g.m := of_decide_eq_true dims
  let k := n/278460
  let u := k%g.m
  have nform : n=278460*k+1 := by
    have raw := (Nat.mod_add_div n 278460).symm
    simpa only [k,base,Nat.add_comm 1] using raw
  have red : (278460*u+1)%e.q=n%e.q := by
    calc
      _ = (278460*k+1)%e.q := by
        rw [eqm]
        dsimp only [u]
        simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_mod]
      _ = _ := congrArg (fun b : Nat => b%e.q) nform.symm
  have got := List.all_eq_true.mp table u (List.mem_range.mpr (Nat.mod_lt _ gm))
  rcases Bool.or_eq_true_iff.mp got with h|h
  · simpa only [red] using h
  · exact (missing (List.any_eq_true.mpr ⟨g,mem,h⟩)).elim


#print axioms complement_sound
