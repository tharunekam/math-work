import ConcreteStrips
import LeftSeed

namespace Rule30SeedFlux
open Rule30LeftSeed
open Rule30Packed (read)

def col (j n : Nat) :=
  physical 1 (71609+n) ((j:Int)-1-((71609+n:Nat):Int))

def rel (s : Nat) := (s+7)%16
def settled (j s : Nat) := col j (rel s)

private theorem row_eq (row : Nat) (reach : run 53562 1 71609=row)
    (j n : Nat) (hj : j≤53562) :
    col j n=read (run 53562 row n) ((j:Int)-1) := by
  unfold col physical
  rw [show (j:Int)-1-((71609+n:Nat):Int)+((71609+n:Nat):Int)=(j:Int)-1 by omega,
    ←exact_prefix 53562 1 (71609+n) ((j:Int)-1) (by omega),run_add,reach]

private theorem cotick (j n : Nat) :
    col (j+2) (n+1)=(col j n ^^ (col (j+1) n || col (j+2) n)) := by
  let a := 71609+n
  let z := ((j+2:Nat):Int)-1-((a+1:Nat):Int)
  change physical 1 (a+1) z =
    (physical 1 a ((j:Int)-1-(a:Int)) ^^
    (physical 1 a (((j+1:Nat):Int)-1-(a:Int)) || physical 1 a (((j+2:Nat):Int)-1-(a:Int))))
  rw [physical_rule]
  have l := congrArg (physical 1 a) (show z-1=(j:Int)-1-(a:Int) by dsimp [z]; omega)
  have m := congrArg (physical 1 a) (show z=((j+1:Nat):Int)-1-(a:Int) by dsimp [z]; omega)
  have r := congrArg (physical 1 a) (show z+1=((j+2:Nat):Int)-1-(a:Int) by dsimp [z]; omega)
  rw [l,m,r]

private theorem wt : ∀ s : Fin 16, (65535:Nat).testBit s.val=true := by decide +kernel

/-- A checked return of the real singleton prefix and samples on its boundary give a
zero Green sum over all 53,451 removed actual pair diagonals. -/
theorem left (row : Nat) (reach : run 53562 1 71609=row)
    (loop : run 53562 row 16=row)
    (first : ∀ i : Fin 16, (run 53562 row i.val).testBit 0=true)
    (inner0 : ∀ n, physical 1 (71609+n) ((53450:Int)-((71609+n:Nat):Int)) =
      (52512:Nat).testBit ((71609+n)%16))
    (inner1 : ∀ n, physical 1 (71609+n) ((53451:Int)-((71609+n:Nat):Int)) =
      (27638:Nat).testBit ((71609+n)%16))
    (t : Nat) :
    Rule30PairFlux.total (fun j => Rule30Flux16.mask (1+j)
      (Rule30PairFlux.pair (settled (j+1)) (settled (j+2))) t) 53451=false := by
  apply Rule30SilentStrips.left
  · intro j s
    unfold settled rel
    rw [Nat.mod_add_mod]
  · intro j hj s
    unfold settled
    have phase : rel ((s+1)%16)=(rel s+1)%16 := by unfold rel; omega
    have cyc : col (j+2) ((rel s+1)%16)=col (j+2) (rel s+1) := by
      rw [row_eq row reach _ _ (by omega),row_eq row reach _ _ (by omega),from_return _ _ _ loop]
    rw [phase,cyc,cotick]
  · funext s
    rw [show settled 0 s=col 0 (rel s) by rfl,row_eq row reach _ _ (by decide)]
    simp [Rule30Packed.read,Rule30SilentStrips.word]
  · funext s
    rw [show settled 1 s=col 1 (rel s) by rfl,row_eq row reach _ _ (by decide)]
    have one:=first ⟨rel s,Nat.mod_lt _ (by decide)⟩
    have all:=wt ⟨s%16,Nat.mod_lt _ (by decide)⟩
    change (run 53562 row (rel s)).testBit 0=(65535:Nat).testBit (s%16)
    exact one.trans all.symm
  · funext s
    change physical 1 (71609+rel s) ((53450:Int)-((71609+rel s:Nat):Int))=_
    change physical 1 (71609+rel s) ((53450:Int)-((71609+rel s:Nat):Int))=(52512:Nat).testBit (s%16)
    rw [inner0,show (71609+rel s)%16=s%16 by unfold rel; omega]
  · funext s
    change physical 1 (71609+rel s) ((53451:Int)-((71609+rel s:Nat):Int))=_
    change physical 1 (71609+rel s) ((53451:Int)-((71609+rel s:Nat):Int))=(27638:Nat).testBit (s%16)
    rw [inner1,show (71609+rel s)%16=s%16 by unfold rel; omega]

end Rule30SeedFlux
#print axioms Rule30SeedFlux.left
