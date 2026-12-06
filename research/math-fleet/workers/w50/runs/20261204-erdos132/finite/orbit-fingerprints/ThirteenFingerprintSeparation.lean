import ThirteenFingerprint00
import ThirteenFingerprint01
import ThirteenFingerprint02
import ThirteenFingerprint03
import ThirteenFingerprint04
import ThirteenFingerprint05
import ThirteenFingerprint06
import ThirteenFingerprint07
import ThirteenFingerprint08
import ThirteenFingerprint09
import ThirteenFingerprint10
import ThirteenFingerprint11
import ThirteenFingerprint12
import ThirteenFingerprint

namespace Erdos132.ThirteenFingerprint
open Erdos132.ThirteenWordOrbit (representative)
set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

def groups : List (List (Fin 325 × ℕ)) := [
  ThirteenFingerprint00.rows,
  ThirteenFingerprint01.rows,
  ThirteenFingerprint02.rows,
  ThirteenFingerprint03.rows,
  ThirteenFingerprint04.rows,
  ThirteenFingerprint05.rows,
  ThirteenFingerprint06.rows,
  ThirteenFingerprint07.rows,
  ThirteenFingerprint08.rows,
  ThirteenFingerprint09.rows,
  ThirteenFingerprint10.rows,
  ThirteenFingerprint11.rows,
  ThirteenFingerprint12.rows]
def rows : List (Fin 325 × ℕ) := groups.flatten

def recover (value : ℕ) : Option (Fin 325) := (rows.find? fun r => r.2 == value).map Prod.fst

private theorem indices : rows.map Prod.fst=List.finRange 325 := by decide
private theorem inverses : rows.all (fun r => decide (recover r.2=some r.1))=true := by decide

private theorem certified {r : Fin 325 × ℕ} (mem : r∈rows) : fingerprint (representative r.1)=r.2 := by
  obtain ⟨group,listed,inside⟩ := List.mem_flatten.mp mem
  simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ThirteenFingerprint00.certified inside
  · exact ThirteenFingerprint01.certified inside
  · exact ThirteenFingerprint02.certified inside
  · exact ThirteenFingerprint03.certified inside
  · exact ThirteenFingerprint04.certified inside
  · exact ThirteenFingerprint05.certified inside
  · exact ThirteenFingerprint06.certified inside
  · exact ThirteenFingerprint07.certified inside
  · exact ThirteenFingerprint08.certified inside
  · exact ThirteenFingerprint09.certified inside
  · exact ThirteenFingerprint10.certified inside
  · exact ThirteenFingerprint11.certified inside
  · exact ThirteenFingerprint12.certified inside

theorem recovered (i : Fin 325) : recover (fingerprint (representative i))=some i := by
  have has : i ∈ rows.map Prod.fst := indices.symm ▸ List.mem_finRange i
  obtain ⟨⟨j,value⟩,mem,eq⟩ := List.mem_map.mp has
  change j=i at eq
  subst j
  have actual := certified mem
  change fingerprint (representative i)=value at actual
  rw [actual]
  exact of_decide_eq_true (List.all_eq_true.mp inverses (i,value) mem)

/-- The named roots admit no relabelling preserving all edge equalities unless their indices coincide. -/
theorem separates {i j : Fin 325} {σ : Equiv.Perm Vertex}
    (h : Preserves (representative i) (representative j) σ) : i=j := by
  have eq := congrArg recover (invariant h)
  rw [recovered,recovered] at eq
  exact Option.some.inj eq

end Erdos132.ThirteenFingerprint
#print axioms Erdos132.ThirteenFingerprint.recovered
#print axioms Erdos132.ThirteenFingerprint.separates
