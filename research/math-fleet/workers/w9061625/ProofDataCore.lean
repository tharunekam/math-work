import PrimeCertificateQuadratic
import PackedRows

namespace PartitionPrimeData
open PartitionPrimeCertificate

/-- The certificate stores a sequence of base-128 varints, little-endian by byte.
Any excess bytes beyond the fixed reader limit give an ordinary natural value;
the arithmetic soundness check is independent of encoding validity. -/
def readVar : Nat → Nat → Nat × Nat
  | 0, z => (0,z)
  | fuel+1, z =>
    let b := z % 256
    let tail := z / 256
    if b < 128 then (b,tail) else
      let higher := readVar fuel tail
      (b % 128 + 128 * higher.1,higher.2)

def takeVar (z : Nat) := readVar 48 z

def readFactors : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | fuel+1, z =>
    if z = 0 then [] else
      let f := takeVar z
      let tag := f.1 - 1
      if tag % 2 = 0 then (tag/2,1) :: readFactors fuel f.2 else
        let e := takeVar f.2
        (tag/2,e.1) :: readFactors fuel e.2

def factorsAt (z : Nat) : List (Nat × Nat) := readFactors 32 z

def ordinaryRow (i : Nat) : Row :=
  let p := takeVar (ordinaryCode i)
  let a := takeVar p.2
  ⟨p.1,a.1,factorsAt a.2⟩

def primeValue (index : Nat) : Nat :=
  if index < ordinaryCount then (ordinaryRow index).value else 2

def prior (i index : Nat) : Nat :=
  if index < i ∧ index < ordinaryCount then (ordinaryRow index).value else 2

def ordinaryOK (i : Nat) : Bool :=
  let row := ordinaryRow i
  let fs := row.factors.map fun f => (prior i f.1,f.2)
  row.value == 2 ||
    (1 < row.value && factorProduct fs == row.value-1 &&
     modPow row.value row.witness (row.value-1) == 1 &&
     fs.all fun f => modPow row.value row.witness ((row.value-1)/f.1) != 1)

private def allRows : Array Row := Array.ofFn (n := ordinaryCount) fun i => ordinaryRow i.val

/-- Transfer the random-access checks to the general Lucas traversal once. -/
theorem primeValues {P : Nat → Prop} (rules : LucasRules P)
    (h : ∀ i, i < ordinaryCount → ordinaryOK i = true) (j : Nat) : P (primeValue j) := by
  have valid (i : Fin allRows.size) : validAt allRows i = true := by
    have hi : i.val < ordinaryCount := by simpa [allRows] using i.isLt
    simpa [validAt, factorAt, allRows, ordinaryOK, prior] using h i.val hi
  unfold primeValue
  split
  · rename_i bound
    let t : Fin allRows.size := ⟨j,by simpa [allRows] using bound⟩
    have pr := allPrime rules allRows valid t
    simpa [allRows,t] using pr
  · exact rules.two

structure Witness where
  k : Nat
  ordinaryIndex : Nat
  D : Nat
  v : Nat
  factors : List (Nat × Nat)

def witnessRow (n : Nat) : Witness :=
  let k := takeVar (witnessCode n)
  let tag := takeVar k.2
  let d := takeVar tag.2
  let v := takeVar d.2
  ⟨k.1,tag.1,d.1,v.1,(factorsAt v.2).map fun f => (primeValue f.1,f.2)⟩

def cayley (N D v : Nat) : Coords :=
  let h := (v*v%N + N - D%N)%N
  let inv := modPow N h (N-2)
  ((v*v+D)*inv%N,2*v*inv%N)

def expression (p q : Nat → Nat) (n k : Nat) : Nat := k*p n*q n*(p n-q n)-1

def witnessOK (p q : Nat → Nat) (n : Nat) : Bool :=
  let row := witnessRow n
  let N := expression p q n row.k
  0 < row.k && row.k ≤ n &&
    (if row.ordinaryIndex = 0 then plusValid N row.D (cayley N row.D row.v) row.factors
     else primeValue (row.ordinaryIndex-1) == N)

theorem factorsKnown {P : Nat → Prop} (known : ∀ i, P (primeValue i)) (n : Nat) :
    ∀ f ∈ (witnessRow n).factors, P f.1 := by
  intro f member
  dsimp [witnessRow] at member
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
  exact known x.1

/-- A finite family of fixed-size blocks can be discharged independently. -/
def checkBlock (test : Nat → Bool) (stop size i : Nat) : Bool :=
  (List.range size).all fun j => !(i*size+j < stop) || test (i*size+j)

theorem checkBlock_sound (test : Nat → Bool) (stop size : Nat) (pos : 0 < size)
    (blocks : ∀ b, b ≤ (stop-1)/size → checkBlock test stop size b = true)
    (i : Nat) (hi : i < stop) : test i = true := by
  have rem : i%size ∈ List.range size := List.mem_range.mpr (Nat.mod_lt _ pos)
  have hb := blocks (i/size) (Nat.div_le_div_right (by omega : i ≤ stop-1))
  have yes := List.all_eq_true.mp hb (i%size) rem
  have eq : i/size*size + i%size = i := by
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div i size
  simpa [eq,hi] using yes

theorem witness_from_checks {P : Nat → Prop} (p q : Nat → Nat) (n : Nat)
    (plusRule : ∀ N D g fs, (∀ f ∈ fs, P f.1) → plusValid N D g fs = true → P N)
    (known : ∀ i, P (primeValue i)) (valid : witnessOK p q n = true) :
    ∃ k, 0 < k ∧ k ≤ n ∧ P (expression p q n k) := by
  simp only [witnessOK, Bool.and_eq_true_iff, decide_eq_true_eq] at valid
  obtain ⟨⟨pos,le⟩,test⟩ := valid
  let row := witnessRow n
  refine ⟨row.k,pos,le,?_⟩
  by_cases tag : row.ordinaryIndex = 0
  · apply plusRule _ row.D (cayley _ row.D row.v) row.factors
    · exact factorsKnown known n
    · simpa only [row, if_pos tag] using test
  · have eq : primeValue (row.ordinaryIndex-1) = expression p q n row.k := by
      exact beq_iff_eq.mp (by simpa only [row, if_neg tag] using test)
    rw [← eq]
    exact known _

end PartitionPrimeData
