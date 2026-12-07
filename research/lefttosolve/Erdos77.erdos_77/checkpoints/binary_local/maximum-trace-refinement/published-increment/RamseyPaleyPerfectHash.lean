prelude
import RamseyPaleyCompression
import Init.Data.Fin.Lemmas
import Init.Data.Nat.Lemmas

namespace Erdos77PaleyPerfectHash

open Erdos77PaleyCompression

/-- Only the five pentagon representatives are used at a rim-coordinate pair. -/
def inRow (p : Fin 10) (x : Fin 5) : Bool :=
  (actualRows[p.val]?.getD []).contains (point x.val)

def rectangle (p q : Fin 10) (z x : Fin 5) : Bool :=
  inRow p x && inRow q (2*x+z)

private def uniqueAt (p : Fin 10) : Prop := ∀ (q : Fin 10) (z x y : Fin 5),
  rectangle p q z x = true → rectangle p q z y = true → x=y

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt0 : uniqueAt 0 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt1 : uniqueAt 1 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt2 : uniqueAt 2 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt3 : uniqueAt 3 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt4 : uniqueAt 4 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt5 : uniqueAt 5 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt6 : uniqueAt 6 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt7 : uniqueAt 7 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt8 : uniqueAt 8 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem uniqueAt9 : uniqueAt 9 := by
  unfold uniqueAt rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

theorem one_per_checksum (p : Fin 10) : uniqueAt p :=
  Fin.cases uniqueAt0 (Fin.cases uniqueAt1 (Fin.cases uniqueAt2 (Fin.cases uniqueAt3 (Fin.cases uniqueAt4 (Fin.cases uniqueAt5 (Fin.cases uniqueAt6 (Fin.cases uniqueAt7 (Fin.cases uniqueAt8 (Fin.cases uniqueAt9 (fun i => Fin.elim0 i)))))))))) p

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem missing_checksum : ∀ (p q : Fin 10),
    ∃ z : Fin 5, ∀ x : Fin 5, rectangle p q z x = false := by
  unfold rectangle inRow
  rw [exact_actual_rows]
  decide +kernel

/-- A five-perfect hash family has a column with all five symbols whenever
five different rows are chosen. -/
def FivePerfect {m n : Nat} (H : Fin m → Fin n → Fin 5) : Prop :=
  ∀ f : Fin 5 → Fin m, (∀ a b, f a = f b → a=b) →
    ∃ j, ∀ z : Fin 5, ∃ a, H (f a) j = z

/-- Of five pair-code messages in the same actual Paley rectangle, some two
are equal. A message comprises a hash-family index and n free pentagon symbols. -/
theorem no_five_in_witness_product {m n : Nat} (H : Fin m → Fin n → Fin 5)
    (hash : FivePerfect H) (p q : Fin n → Fin 10)
    (msg : Fin 5 → Fin m × (Fin n → Fin 5))
    (inside : ∀ a j, rectangle (p j) (q j) (H (msg a).1 j) ((msg a).2 j) = true) :
    ¬ (∀ a b, msg a = msg b → a=b) := by
  intro separate
  have hash_inj (a b : Fin 5) (he : (msg a).1 = (msg b).1) : a=b := by
    apply separate a b
    apply Prod.ext he
    funext j
    have h := inside b j
    rw [← he] at h
    exact one_per_checksum _ _ _ _ _ (inside a j) h
  obtain ⟨j,hj⟩ := hash (fun a => (msg a).1) hash_inj
  obtain ⟨z,hz⟩ := missing_checksum (p j) (q j)
  obtain ⟨a,ha⟩ := hj z
  have hh := inside a j
  rw [ha] at hh
  exact (by decide : false ≠ true) ((hz _).symm.trans hh)

theorem sampling_slack :
    601*201^5 + 2823678998399 = 625*200^5 ∧
    (5:Nat)^5 - 5*4*3*2*1 = 5*601 := by decide +kernel

end Erdos77PaleyPerfectHash

#print axioms Erdos77PaleyPerfectHash.one_per_checksum
#print axioms Erdos77PaleyPerfectHash.missing_checksum
#print axioms Erdos77PaleyPerfectHash.no_five_in_witness_product
#print axioms Erdos77PaleyPerfectHash.sampling_slack
