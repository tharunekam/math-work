import ElevenCappedDeck

namespace Erdos132.ElevenTemplateBudget.Nontriangular

def models : List Model := [model6, model19, model62, model63, model139]

/-- Maximum multiplicity and sum of squared multiplicities. Both quantities
are invariant under relabelling the five distances. -/
def signature (p : Counts) : Nat × Nat :=
  ((extremes p).2, p.a*p.a + p.b*p.b + p.c*p.c + p.d*p.d + p.e*p.e)

def signatures : List (Nat × Nat) := [(13,467),(15,525),(10,425),(9,405)]

theorem listed_signature (m : Model) (hm : m ∈ models) : signature m.base ∈ signatures := by
  have checked : models.all (fun c => signatures.contains (signature c.base)) = true := by decide
  simpa using List.all_eq_true.mp checked m hm

def compatible (full row : Counts) (k : Nat) : Bool :=
  signatures.contains (signature (deleted full row k))

/-- Every edge of a given incoming colour consumes one old vertex at which
deleting an edge of that colour leaves an admissible ten-site histogram. -/
def capacity (m : Model) (q : Counts) : Bool :=
  let full := add m.base q
  colors.all fun k => entry q k == 0 ||
    decide (entry q k ≤ m.rows.countP (fun row => compatible full row k))

private theorem capacity_of_assignment (m : Model) (xs : Assignment)
    (rows : m.rows=xs.map Prod.fst)
    (cards : ∀ p ∈ xs, signature (deleted (add m.base (assigned xs)) p.1 p.2) ∈ signatures) :
    capacity m (assigned xs) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  apply Bool.or_eq_true_iff.mpr
  right
  apply decide_eq_true
  rw [entry_assigned xs k hk,rows,List.countP_map]
  unfold receiving
  rw [← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro p hp same
  have eq : p.2 = k := by simpa using same
  simpa [Function.comp_def,compatible,← eq] using cards p hp

private def good (m : Model) (q : Counts) : Bool :=
  (q == twos && m == model139) || !capacity m q

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem grade6 : (increments 10).all (good model6) = true := by decide +kernel
private theorem grade19 : (increments 10).all (good model19) = true := by decide +kernel
private theorem grade62 : (increments 10).all (good model62) = true := by decide +kernel
private theorem grade63 : (increments 10).all (good model63) = true := by decide +kernel
private theorem grade139 : (increments 10).all (good model139) = true := by decide +kernel

private theorem recognized (m : Model) (hm : m ∈ models) (q : Counts)
    (sum : total q = 10) (ok : capacity m q = true) : q=twos ∧ m=model139 := by
  have checked : models.all (fun c => (increments 10).all (good c)) = true := by
    simp [models,grade6,grade19,grade62,grade63,grade139]
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked m hm) q (mem_increments q sum)
  simpa [good,ok] using h

private theorem regularRows : model139.rows.all (fun row => colors.all (fun k =>
    !compatible (add model139.base twos) row k || decide (insertColour row k=twos))) = true := by
  decide +kernel

/-- If every ten-site deletion has a nontriangular template, the new vertex
has two incident edges in each hue and the ten old vertices do as well. -/
theorem regular_assignment (m : Model) (hm : m ∈ models) (xs : Assignment)
    (ten : xs.length=10) (rows : m.rows=xs.map Prod.fst) (valid : ∀ p ∈ xs, p.2 ∈ colors)
    (cards : ∀ p ∈ xs, signature (deleted (add m.base (assigned xs)) p.1 p.2) ∈ signatures) :
    assigned xs=twos ∧ m=model139 ∧ ∀ p ∈ xs, insertColour p.1 p.2=twos := by
  obtain ⟨q,rfl⟩ := recognized m hm _ ((total_assigned xs valid).trans ten)
    (capacity_of_assignment m xs rows cards)
  refine ⟨q,rfl,?_⟩
  intro p hp
  have hr : p.1 ∈ model139.rows := rows ▸ List.mem_map.mpr ⟨p,hp,rfl⟩
  have hc := List.all_eq_true.mp (List.all_eq_true.mp regularRows p.1 hr) p.2 (valid p hp)
  have h := cards p hp
  rw [q] at h
  simpa [compatible,h] using hc

end Erdos132.ElevenTemplateBudget.Nontriangular

#print axioms Erdos132.ElevenTemplateBudget.Nontriangular.regular_assignment
