import E128Session1a4f.Numeric.Shard000
import E128Session1a4f.Numeric.Shard001
import E128Session1a4f.Numeric.Shard002
import E128Session1a4f.Numeric.Shard003
import E128Session1a4f.Numeric.Shard004
import E128Session1a4f.Numeric.Shard005
import E128Session1a4f.Numeric.Shard006
import E128Session1a4f.Numeric.Shard007
import E128Session1a4f.Numeric.Shard008
import E128Session1a4f.Numeric.Shard009
import E128Session1a4f.Numeric.Shard010
import E128Session1a4f.Numeric.Shard011
import E128Session1a4f.Numeric.Shard012
import E128Session1a4f.Numeric.Shard013
import E128Session1a4f.Numeric.Shard014
import E128Session1a4f.Numeric.Shard015
import E128Session1a4f.Numeric.Shard016
import E128Session1a4f.Numeric.Shard017
import E128Session1a4f.Numeric.Shard018
import E128Session1a4f.Numeric.Shard019
import E128Session1a4f.Numeric.Shard020
import E128Session1a4f.Numeric.Shard021
import E128Session1a4f.Numeric.Shard022
import E128Session1a4f.Numeric.Shard023
import E128Session1a4f.Numeric.Shard024
import E128Session1a4f.Numeric.Shard025
import E128Session1a4f.Numeric.Shard026
import E128Session1a4f.Numeric.Shard027
import E128Session1a4f.Numeric.Shard028
import E128Session1a4f.Numeric.Shard029
import E128Session1a4f.Numeric.Shard030
import E128Session1a4f.Numeric.Shard031
import E128Session1a4f.Numeric.Shard032

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 100000000

namespace E128Session1a4f.Numeric.Full
open E128Session1a4f.Compact



def normal0 : IVec := tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 1, 0]

def beta0 : ℤ := 20

def geSystem0 : LinearSystem 23 := baseSystem.append normal0 beta0

def leSystem0 : LinearSystem 23 := baseSystem.append (fun i => -normal0 i) (-beta0)

def normal1 : IVec := tab [0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]

def beta1 : ℤ := 20

def geSystem1 : LinearSystem 24 := geSystem0.append normal1 beta1

def leSystem1 : LinearSystem 24 := geSystem0.append (fun i => -normal1 i) (-beta1)

def normal2 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 0]

def beta2 : ℤ := 20

def geSystem2 : LinearSystem 25 := geSystem1.append normal2 beta2

def leSystem2 : LinearSystem 25 := geSystem1.append (fun i => -normal2 i) (-beta2)

def normal3 : IVec := tab [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0]

def beta3 : ℤ := 20

def geSystem3 : LinearSystem 26 := geSystem2.append normal3 beta3

def leSystem3 : LinearSystem 26 := geSystem2.append (fun i => -normal3 i) (-beta3)

def normal5 : IVec := tab [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 0]

def beta5 : ℤ := 20

def geSystem5 : LinearSystem 27 := leSystem3.append normal5 beta5

def leSystem5 : LinearSystem 27 := leSystem3.append (fun i => -normal5 i) (-beta5)

def normal7 : IVec := tab [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0]

def beta7 : ℤ := 20

def geSystem7 : LinearSystem 28 := leSystem5.append normal7 beta7

def leSystem7 : LinearSystem 28 := leSystem5.append (fun i => -normal7 i) (-beta7)

def tree7 : ProofTree 27 := .split normal7 beta7 Shard002.tree Shard003.tree

theorem checked7 : CheckTree leSystem5 graph tree7 := ⟨Shard002.checked, Shard003.checked⟩

def tree5 : ProofTree 26 := .split normal5 beta5 Shard001.tree tree7

theorem checked5 : CheckTree leSystem3 graph tree5 := ⟨Shard001.checked, checked7⟩

def tree3 : ProofTree 25 := .split normal3 beta3 Shard000.tree tree5

theorem checked3 : CheckTree geSystem2 graph tree3 := ⟨Shard000.checked, checked5⟩

def normal10 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 1, 0, 0]

def beta10 : ℤ := 20

def geSystem10 : LinearSystem 26 := leSystem2.append normal10 beta10

def leSystem10 : LinearSystem 26 := leSystem2.append (fun i => -normal10 i) (-beta10)

def normal11 : IVec := tab [0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0]

def beta11 : ℤ := 20

def geSystem11 : LinearSystem 27 := geSystem10.append normal11 beta11

def leSystem11 : LinearSystem 27 := geSystem10.append (fun i => -normal11 i) (-beta11)

def normal13 : IVec := tab [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0]

def beta13 : ℤ := 20

def geSystem13 : LinearSystem 28 := leSystem11.append normal13 beta13

def leSystem13 : LinearSystem 28 := leSystem11.append (fun i => -normal13 i) (-beta13)

def tree13 : ProofTree 27 := .split normal13 beta13 Shard005.tree Shard006.tree

theorem checked13 : CheckTree leSystem11 graph tree13 := ⟨Shard005.checked, Shard006.checked⟩

def tree11 : ProofTree 26 := .split normal11 beta11 Shard004.tree tree13

theorem checked11 : CheckTree geSystem10 graph tree11 := ⟨Shard004.checked, checked13⟩

def normal16 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta16 : ℤ := 20

def geSystem16 : LinearSystem 27 := leSystem10.append normal16 beta16

def leSystem16 : LinearSystem 27 := leSystem10.append (fun i => -normal16 i) (-beta16)

def normal18 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 1]

def beta18 : ℤ := 20

def geSystem18 : LinearSystem 28 := leSystem16.append normal18 beta18

def leSystem18 : LinearSystem 28 := leSystem16.append (fun i => -normal18 i) (-beta18)

def normal20 : IVec := tab [1, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1]

def beta20 : ℤ := 20

def geSystem20 : LinearSystem 29 := leSystem18.append normal20 beta20

def leSystem20 : LinearSystem 29 := leSystem18.append (fun i => -normal20 i) (-beta20)

def normal22 : IVec := tab [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta22 : ℤ := 20

def geSystem22 : LinearSystem 30 := leSystem20.append normal22 beta22

def leSystem22 : LinearSystem 30 := leSystem20.append (fun i => -normal22 i) (-beta22)

def normal23 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1]

def beta23 : ℤ := 20

def geSystem23 : LinearSystem 31 := geSystem22.append normal23 beta23

def leSystem23 : LinearSystem 31 := geSystem22.append (fun i => -normal23 i) (-beta23)

def tree23 : ProofTree 30 := .split normal23 beta23 Shard010.tree Shard011.tree

theorem checked23 : CheckTree geSystem22 graph tree23 := ⟨Shard010.checked, Shard011.checked⟩

def tree22 : ProofTree 29 := .split normal22 beta22 tree23 Shard012.tree

theorem checked22 : CheckTree leSystem20 graph tree22 := ⟨checked23, Shard012.checked⟩

def tree20 : ProofTree 28 := .split normal20 beta20 Shard009.tree tree22

theorem checked20 : CheckTree leSystem18 graph tree20 := ⟨Shard009.checked, checked22⟩

def tree18 : ProofTree 27 := .split normal18 beta18 Shard008.tree tree20

theorem checked18 : CheckTree leSystem16 graph tree18 := ⟨Shard008.checked, checked20⟩

def tree16 : ProofTree 26 := .split normal16 beta16 Shard007.tree tree18

theorem checked16 : CheckTree leSystem10 graph tree16 := ⟨Shard007.checked, checked18⟩

def tree10 : ProofTree 25 := .split normal10 beta10 tree11 tree16

theorem checked10 : CheckTree leSystem2 graph tree10 := ⟨checked11, checked16⟩

def tree2 : ProofTree 24 := .split normal2 beta2 tree3 tree10

theorem checked2 : CheckTree geSystem1 graph tree2 := ⟨checked3, checked10⟩

def tree1 : ProofTree 23 := .split normal1 beta1 tree2 Shard013.tree

theorem checked1 : CheckTree geSystem0 graph tree1 := ⟨checked2, Shard013.checked⟩

def normal28 : IVec := tab [0, 1, 1, 0, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1]

def beta28 : ℤ := 20

def geSystem28 : LinearSystem 24 := leSystem0.append normal28 beta28

def leSystem28 : LinearSystem 24 := leSystem0.append (fun i => -normal28 i) (-beta28)

def normal29 : IVec := tab [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 1, 0]

def beta29 : ℤ := 20

def geSystem29 : LinearSystem 25 := geSystem28.append normal29 beta29

def leSystem29 : LinearSystem 25 := geSystem28.append (fun i => -normal29 i) (-beta29)

def tree29 : ProofTree 24 := .split normal29 beta29 Shard014.tree Shard015.tree

theorem checked29 : CheckTree geSystem28 graph tree29 := ⟨Shard014.checked, Shard015.checked⟩

def normal32 : IVec := tab [1, 1, 1, 1, 0, 1, 0, 0, 0, 1, 1, 0, 1, 1]

def beta32 : ℤ := 20

def geSystem32 : LinearSystem 25 := leSystem28.append normal32 beta32

def leSystem32 : LinearSystem 25 := leSystem28.append (fun i => -normal32 i) (-beta32)

def normal33 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta33 : ℤ := 20

def geSystem33 : LinearSystem 26 := geSystem32.append normal33 beta33

def leSystem33 : LinearSystem 26 := geSystem32.append (fun i => -normal33 i) (-beta33)

def normal34 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta34 : ℤ := 20

def geSystem34 : LinearSystem 27 := geSystem33.append normal34 beta34

def leSystem34 : LinearSystem 27 := geSystem33.append (fun i => -normal34 i) (-beta34)

def normal36 : IVec := tab [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0]

def beta36 : ℤ := 20

def geSystem36 : LinearSystem 28 := leSystem34.append normal36 beta36

def leSystem36 : LinearSystem 28 := leSystem34.append (fun i => -normal36 i) (-beta36)

def normal38 : IVec := tab [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta38 : ℤ := 20

def geSystem38 : LinearSystem 29 := leSystem36.append normal38 beta38

def leSystem38 : LinearSystem 29 := leSystem36.append (fun i => -normal38 i) (-beta38)

def normal39 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta39 : ℤ := 20

def geSystem39 : LinearSystem 30 := geSystem38.append normal39 beta39

def leSystem39 : LinearSystem 30 := geSystem38.append (fun i => -normal39 i) (-beta39)

def normal41 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1]

def beta41 : ℤ := 20

def geSystem41 : LinearSystem 31 := leSystem39.append normal41 beta41

def leSystem41 : LinearSystem 31 := leSystem39.append (fun i => -normal41 i) (-beta41)

def normal43 : IVec := tab [0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0]

def beta43 : ℤ := 20

def geSystem43 : LinearSystem 32 := leSystem41.append normal43 beta43

def leSystem43 : LinearSystem 32 := leSystem41.append (fun i => -normal43 i) (-beta43)

def normal45 : IVec := tab [1, 1, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0]

def beta45 : ℤ := 20

def geSystem45 : LinearSystem 33 := leSystem43.append normal45 beta45

def leSystem45 : LinearSystem 33 := leSystem43.append (fun i => -normal45 i) (-beta45)

def tree45 : ProofTree 32 := .split normal45 beta45 Shard021.tree Shard022.tree

theorem checked45 : CheckTree leSystem43 graph tree45 := ⟨Shard021.checked, Shard022.checked⟩

def tree43 : ProofTree 31 := .split normal43 beta43 Shard020.tree tree45

theorem checked43 : CheckTree leSystem41 graph tree43 := ⟨Shard020.checked, checked45⟩

def tree41 : ProofTree 30 := .split normal41 beta41 Shard019.tree tree43

theorem checked41 : CheckTree leSystem39 graph tree41 := ⟨Shard019.checked, checked43⟩

def tree39 : ProofTree 29 := .split normal39 beta39 Shard018.tree tree41

theorem checked39 : CheckTree geSystem38 graph tree39 := ⟨Shard018.checked, checked41⟩

def tree38 : ProofTree 28 := .split normal38 beta38 tree39 Shard023.tree

theorem checked38 : CheckTree leSystem36 graph tree38 := ⟨checked39, Shard023.checked⟩

def tree36 : ProofTree 27 := .split normal36 beta36 Shard017.tree tree38

theorem checked36 : CheckTree leSystem34 graph tree36 := ⟨Shard017.checked, checked38⟩

def tree34 : ProofTree 26 := .split normal34 beta34 Shard016.tree tree36

theorem checked34 : CheckTree geSystem33 graph tree34 := ⟨Shard016.checked, checked36⟩

def normal49 : IVec := tab [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0]

def beta49 : ℤ := 20

def geSystem49 : LinearSystem 27 := leSystem33.append normal49 beta49

def leSystem49 : LinearSystem 27 := leSystem33.append (fun i => -normal49 i) (-beta49)

def normal51 : IVec := tab [1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1]

def beta51 : ℤ := 20

def geSystem51 : LinearSystem 28 := leSystem49.append normal51 beta51

def leSystem51 : LinearSystem 28 := leSystem49.append (fun i => -normal51 i) (-beta51)

def normal52 : IVec := tab [1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1]

def beta52 : ℤ := 20

def geSystem52 : LinearSystem 29 := geSystem51.append normal52 beta52

def leSystem52 : LinearSystem 29 := geSystem51.append (fun i => -normal52 i) (-beta52)

def normal54 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 0, 1, 1]

def beta54 : ℤ := 20

def geSystem54 : LinearSystem 30 := leSystem52.append normal54 beta54

def leSystem54 : LinearSystem 30 := leSystem52.append (fun i => -normal54 i) (-beta54)

def normal55 : IVec := tab [0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0, 0]

def beta55 : ℤ := 20

def geSystem55 : LinearSystem 31 := geSystem54.append normal55 beta55

def leSystem55 : LinearSystem 31 := geSystem54.append (fun i => -normal55 i) (-beta55)

def normal57 : IVec := tab [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 1, 0, 0, 1]

def beta57 : ℤ := 20

def geSystem57 : LinearSystem 32 := leSystem55.append normal57 beta57

def leSystem57 : LinearSystem 32 := leSystem55.append (fun i => -normal57 i) (-beta57)

def normal58 : IVec := tab [1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 1]

def beta58 : ℤ := 20

def geSystem58 : LinearSystem 33 := geSystem57.append normal58 beta58

def leSystem58 : LinearSystem 33 := geSystem57.append (fun i => -normal58 i) (-beta58)

def tree58 : ProofTree 32 := .split normal58 beta58 Shard027.tree Shard028.tree

theorem checked58 : CheckTree geSystem57 graph tree58 := ⟨Shard027.checked, Shard028.checked⟩

def tree57 : ProofTree 31 := .split normal57 beta57 tree58 Shard029.tree

theorem checked57 : CheckTree leSystem55 graph tree57 := ⟨checked58, Shard029.checked⟩

def tree55 : ProofTree 30 := .split normal55 beta55 Shard026.tree tree57

theorem checked55 : CheckTree geSystem54 graph tree55 := ⟨Shard026.checked, checked57⟩

def tree54 : ProofTree 29 := .split normal54 beta54 tree55 Shard030.tree

theorem checked54 : CheckTree leSystem52 graph tree54 := ⟨checked55, Shard030.checked⟩

def tree52 : ProofTree 28 := .split normal52 beta52 Shard025.tree tree54

theorem checked52 : CheckTree geSystem51 graph tree52 := ⟨Shard025.checked, checked54⟩

def tree51 : ProofTree 27 := .split normal51 beta51 tree52 Shard031.tree

theorem checked51 : CheckTree leSystem49 graph tree51 := ⟨checked52, Shard031.checked⟩

def tree49 : ProofTree 26 := .split normal49 beta49 Shard024.tree tree51

theorem checked49 : CheckTree leSystem33 graph tree49 := ⟨Shard024.checked, checked51⟩

def tree33 : ProofTree 25 := .split normal33 beta33 tree34 tree49

theorem checked33 : CheckTree geSystem32 graph tree33 := ⟨checked34, checked49⟩

def tree32 : ProofTree 24 := .split normal32 beta32 tree33 Shard032.tree

theorem checked32 : CheckTree leSystem28 graph tree32 := ⟨checked33, Shard032.checked⟩

def tree28 : ProofTree 23 := .split normal28 beta28 tree29 tree32

theorem checked28 : CheckTree leSystem0 graph tree28 := ⟨checked29, checked32⟩

def tree0 : ProofTree 22 := .split normal0 beta0 tree1 tree28

theorem checked0 : CheckTree baseSystem graph tree0 := ⟨checked1, checked28⟩

def tree : ProofTree 22 := tree0

theorem tree_checked : CheckTree baseSystem graph tree := checked0

theorem conditional (w : W) (hw : ∀ i, 0 ≤ w i) (hs : baseSystem.Holds w) :
    Good graph w := tree_sound tree baseSystem graph tree_checked w hw hs

open scoped BigOperators
theorem exact_type (w : Fin 14 → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∀ row : Fin 22, 0 ≤ ∑ i : Fin 14,
      (((40 * baseSystem.row row i - baseSystem.beta row : ℤ) : ℝ) * w i)) :
    ∃ t : Fin 14 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w i) ∧
      (∑ i, t i) = (∑ i, w i) / 2 ∧
      (∑ i, ∑ j, (graph.adj i j : ℝ) * t i * t j) ≤ (∑ i, w i)^2 / 25 :=
  conditional w hw hs


end E128Session1a4f.Numeric.Full
