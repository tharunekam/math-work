import ForcingTriangular
import SignedTablePaths
namespace EuclideanMidpointRigidity.Jet.DirichletTables
open EuclideanMidpointRigidity.Jet.Tree (direction)

theorem triangular_force2 (neg : Bool) :
    forcing (withSign neg 1) (paths neg) 2 = force2 neg :=
  (forcing_on_prefix (withSign neg 1) [[], [⟨direction, 1, 1⟩]]
    [path2 neg, path3 neg, path4 neg, path5 neg, path6 neg] 2 (Nat.le_refl 2)).trans (force2_prefix neg)

theorem triangular_force3 (neg : Bool) :
    forcing (withSign neg 1) (paths neg) 3 = force3 neg :=
  (forcing_on_prefix (withSign neg 1) [[], [⟨direction, 1, 1⟩], path2 neg]
    [path3 neg, path4 neg, path5 neg, path6 neg] 3 (Nat.le_refl 3)).trans (force3_prefix neg)

theorem triangular_force4 (neg : Bool) :
    forcing (withSign neg 1) (paths neg) 4 = force4 neg :=
  (forcing_on_prefix (withSign neg 1) [[], [⟨direction, 1, 1⟩], path2 neg, path3 neg]
    [path4 neg, path5 neg, path6 neg] 4 (Nat.le_refl 4)).trans (force4_prefix neg)

theorem triangular_force5 (neg : Bool) :
    forcing (withSign neg 1) (paths neg) 5 = force5 neg :=
  (forcing_on_prefix (withSign neg 1) [[], [⟨direction, 1, 1⟩], path2 neg, path3 neg, path4 neg]
    [path5 neg, path6 neg] 5 (Nat.le_refl 5)).trans (force5_prefix neg)

theorem triangular_force6 (neg : Bool) :
    forcing (withSign neg 1) (paths neg) 6 = force6 neg :=
  (forcing_on_prefix (withSign neg 1) [[], [⟨direction, 1, 1⟩], path2 neg, path3 neg, path4 neg, path5 neg]
    [path6 neg] 6 (Nat.le_refl 6)).trans (force6_prefix neg)

end EuclideanMidpointRigidity.Jet.DirichletTables
