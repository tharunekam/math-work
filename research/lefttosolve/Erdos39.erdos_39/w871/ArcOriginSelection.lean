prelude
import Init.Omega
import Init.Data.List.Erase
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Lemmas

/-! Finite averaging over origins, with actual deletion from the lists of eligible ranks. -/

namespace Erdos39.ArcOriginSelection

abbrev Edge := Nat × Nat

/-- Delete the first endpoint of each listed bad edge; an absent endpoint costs no vertex. -/
def prune : List Nat → List Edge → List Nat
  | vertices, [] => vertices
  | vertices, e::es => prune (vertices.erase e.1) es

theorem prune_subset {vertices : List Nat} (edges : List Edge) {x : Nat}
    (h : x ∈ prune vertices edges) : x ∈ vertices := by
  induction edges generalizing vertices with
  | nil => exact h
  | cons e es ih => exact List.mem_of_mem_erase (ih h)

theorem prune_nodup {vertices : List Nat} (edges : List Edge) (h : vertices.Nodup) :
    (prune vertices edges).Nodup := by
  induction edges generalizing vertices with
  | nil => exact h
  | cons e es ih => exact ih (List.Nodup.erase _ h)

theorem prune_independent {vertices : List Nat} (edges : List Edge) (h : vertices.Nodup)
    (e : Edge) (he : e ∈ edges) : ¬(e.1 ∈ prune vertices edges ∧ e.2 ∈ prune vertices edges) := by
  induction edges generalizing vertices with
  | nil => contradiction
  | cons edge es ih =>
    rcases List.mem_cons.mp he with same | tail
    · subst e
      intro both
      exact h.not_mem_erase (prune_subset es both.1)
    · exact ih (List.Nodup.erase _ h) tail

theorem prune_cost (vertices : List Nat) (edges : List Edge) :
    vertices.length ≤ (prune vertices edges).length + edges.length := by
  induction edges generalizing vertices with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have h1 := ih (vertices.erase e.1)
    have h2 := List.le_length_erase (l:=vertices) (a:=e.1)
    change vertices.length ≤ (prune (vertices.erase e.1) es).length + (es.length+1)
    omega

structure Arc where
  origin : Nat
  eligible : List Nat
  distinct : eligible.Nodup
  bad : List Edge

def survivors (a : Arc) : List Nat := prune a.eligible a.bad

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a + total f as

private theorem total_cost (rows : List Arc) :
    total (fun a => a.eligible.length) rows ≤
      total (fun a => (survivors a).length) rows + total (fun a => a.bad.length) rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons a rows ih =>
    have ha := prune_cost a.eligible a.bad
    simp only [total, survivors] at *
    omega

private theorem total_le (f : Arc → Nat) (rows : List Arc) (m : Nat)
    (h : ∀ r ∈ rows, f r ≤ m) : total f rows ≤ rows.length*m := by
  induction rows with
  | nil => simp [total]
  | cons a rows ih =>
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have ha := h a List.mem_cons_self
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

private theorem maximal (f : Arc → Nat) (a : Arc) (rows : List Arc) :
    ∃ r ∈ a::rows, ∀ q ∈ a::rows, f q ≤ f r := by
  induction rows generalizing a with
  | nil =>
    refine ⟨a, List.mem_cons_self, ?_⟩
    intro q hq
    have he : q=a := by simpa using hq
    exact he ▸ Nat.le_refl _
  | cons b rows ih =>
    obtain ⟨r, hr, hm⟩ := ih b
    by_cases h : f a ≤ f r
    · refine ⟨r, List.mem_cons_of_mem _ hr, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with eq | tail
      · exact eq ▸ h
      · exact hm q tail
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with eq | tail
      · exact eq ▸ Nat.le_refl _
      · have := hm q tail
        omega

/-- The rows are the lists of eligible ranks and bad edges for 2p origins. Counts at
different origins include repeated ranks and edges with their full multiplicities.
The chosen list has distinct eligible vertices and contains no complete bad edge. -/
theorem terminal_selection (p v w n : Nat) (hp : 0 < p) (rows : List Arc)
    (origins : rows.length=2*p)
    (vertices : total (fun a => a.eligible.length) rows = 2*(v*w))
    (edges : total (fun a => a.bad.length) rows ≤ 2*(n*n)) :
    ∃ a ∈ rows, (survivors a).Nodup ∧ (∀ x ∈ survivors a, x ∈ a.eligible) ∧
      (∀ e ∈ a.bad, ¬(e.1 ∈ survivors a ∧ e.2 ∈ survivors a)) ∧
      (v*w-n*n+(p-1))/p ≤ (survivors a).length := by
  have hex : ∃ a ∈ rows, ∀ q ∈ rows, (survivors q).length ≤ (survivors a).length := by
    cases rows with
    | nil => simp at origins; omega
    | cons a rows => exact maximal _ a rows
  obtain ⟨a, ha, all⟩ := hex
  refine ⟨a, ha, prune_nodup _ a.distinct, fun _ hx => prune_subset _ hx,
    prune_independent _ a.distinct, ?_⟩
  have hsum := total_le (fun q => (survivors q).length) rows (survivors a).length all
  rw [origins, Nat.mul_assoc] at hsum
  have hcost := total_cost rows
  rw [vertices] at hcost
  apply (Nat.div_le_iff_le_mul hp).2
  rw [Nat.mul_comm (survivors a).length p]
  omega

private theorem total_ext {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total, total, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem total_const {α : Type} (xs : List α) (k : Nat) :
    total (fun _ => k) xs = xs.length*k := by
  induction xs with
prelude
import Init.Omega
import Init.Data.List.Erase
import Init.Data.List.Nat.TakeDrop
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Lemmas

/-! Finite averaging over origins, with actual deletion from the lists of eligible ranks. -/

namespace Erdos39.ArcOriginSelection

abbrev Edge := Nat × Nat

/-- Delete the first endpoint of each listed bad edge; an absent endpoint costs no vertex. -/
def prune : List Nat → List Edge → List Nat
  | vertices, [] => vertices
  | vertices, e::es => prune (vertices.erase e.1) es

theorem prune_subset {vertices : List Nat} (edges : List Edge) {x : Nat}
    (h : x ∈ prune vertices edges) : x ∈ vertices := by
  induction edges generalizing vertices with
  | nil => exact h
  | cons e es ih => exact List.mem_of_mem_erase (ih h)

theorem prune_nodup {vertices : List Nat} (edges : List Edge) (h : vertices.Nodup) :
    (prune vertices edges).Nodup := by
  induction edges generalizing vertices with
  | nil => exact h
  | cons e es ih => exact ih (List.Nodup.erase _ h)

theorem prune_independent {vertices : List Nat} (edges : List Edge) (h : vertices.Nodup)
    (e : Edge) (he : e ∈ edges) : ¬(e.1 ∈ prune vertices edges ∧ e.2 ∈ prune vertices edges) := by
  induction edges generalizing vertices with
  | nil => contradiction
  | cons edge es ih =>
    rcases List.mem_cons.mp he with same | tail
    · subst e
      intro both
      exact h.not_mem_erase (prune_subset es both.1)
    · exact ih (List.Nodup.erase _ h) tail

theorem prune_cost (vertices : List Nat) (edges : List Edge) :
    vertices.length ≤ (prune vertices edges).length + edges.length := by
  induction edges generalizing vertices with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have h1 := ih (vertices.erase e.1)
    have h2 := List.le_length_erase (l:=vertices) (a:=e.1)
    change vertices.length ≤ (prune (vertices.erase e.1) es).length + (es.length+1)
    omega

structure Arc where
  origin : Nat
  eligible : List Nat
  distinct : eligible.Nodup
  bad : List Edge

def survivors (a : Arc) : List Nat := prune a.eligible a.bad

def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | a::as => f a + total f as

private theorem total_cost (rows : List Arc) :
    total (fun a => a.eligible.length) rows ≤
      total (fun a => (survivors a).length) rows + total (fun a => a.bad.length) rows := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons a rows ih =>
    have ha := prune_cost a.eligible a.bad
    simp only [total, survivors] at *
    omega

private theorem total_le (f : Arc → Nat) (rows : List Arc) (m : Nat)
    (h : ∀ r ∈ rows, f r ≤ m) : total f rows ≤ rows.length*m := by
  induction rows with
  | nil => simp [total]
  | cons a rows ih =>
    have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
    have ha := h a List.mem_cons_self
    simp only [total, List.length_cons, Nat.succ_mul]
    omega

private theorem maximal (f : Arc → Nat) (a : Arc) (rows : List Arc) :
    ∃ r ∈ a::rows, ∀ q ∈ a::rows, f q ≤ f r := by
  induction rows generalizing a with
  | nil =>
    refine ⟨a, List.mem_cons_self, ?_⟩
    intro q hq
    have he : q=a := by simpa using hq
    exact he ▸ Nat.le_refl _
  | cons b rows ih =>
    obtain ⟨r, hr, hm⟩ := ih b
    by_cases h : f a ≤ f r
    · refine ⟨r, List.mem_cons_of_mem _ hr, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with eq | tail
      · exact eq ▸ h
      · exact hm q tail
    · refine ⟨a, List.mem_cons_self, ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with eq | tail
      · exact eq ▸ Nat.le_refl _
      · have := hm q tail
        omega

/-- The rows are the lists of eligible ranks and bad edges for 2p origins. Counts at
different origins include repeated ranks and edges with their full multiplicities.
The chosen list has distinct eligible vertices and contains no complete bad edge. -/
theorem terminal_selection (p v w n : Nat) (hp : 0 < p) (rows : List Arc)
    (origins : rows.length=2*p)
    (vertices : total (fun a => a.eligible.length) rows = 2*(v*w))
    (edges : total (fun a => a.bad.length) rows ≤ 2*(n*n)) :
    ∃ a ∈ rows, (survivors a).Nodup ∧ (∀ x ∈ survivors a, x ∈ a.eligible) ∧
      (∀ e ∈ a.bad, ¬(e.1 ∈ survivors a ∧ e.2 ∈ survivors a)) ∧
      (v*w-n*n+(p-1))/p ≤ (survivors a).length := by
  have hex : ∃ a ∈ rows, ∀ q ∈ rows, (survivors q).length ≤ (survivors a).length := by
    cases rows with
    | nil => simp at origins; omega
    | cons a rows => exact maximal _ a rows
  obtain ⟨a, ha, all⟩ := hex
  refine ⟨a, ha, prune_nodup _ a.distinct, fun _ hx => prune_subset _ hx,
    prune_independent _ a.distinct, ?_⟩
  have hsum := total_le (fun q => (survivors q).length) rows (survivors a).length all
  rw [origins, Nat.mul_assoc] at hsum
  have hcost := total_cost rows
  rw [vertices] at hcost
  apply (Nat.div_le_iff_le_mul hp).2
  rw [Nat.mul_comm (survivors a).length p]
  omega

private theorem total_ext {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [total, total, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem total_const {α : Type} (xs : List α) (k : Nat) :
    total (fun _ => k) xs = xs.length*k := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih => simp only [total, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem total_plus {α : Type} (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, ih]
    omega

private theorem total_transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total (fun x => total (f x) ys) xs = total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp only [total, total_const, Nat.mul_zero]
  | cons a xs ih =>
    rw [total, ih]
    exact (total_plus ys (f a) (fun y => total (fun x => f x y) xs)).symm

private theorem filter_length {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length = total (fun x => if f x then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h, total, ih, Nat.add_comm]

/-- If each of the 2v physical lifts is eligible at w origins, counting the actual
Boolean incidences in either order gives the required vertex numerator. -/
theorem terminal_vertex_incidences (rows : List Arc) (physical : List Nat)
    (acceptsRank : Nat → Nat → Bool) (v w : Nat) (H : physical.length = 2*v)
    (eligible : ∀ a ∈ rows, a.eligible = physical.filter (acceptsRank a.origin))
    (frequency : ∀ i ∈ physical, (rows.filter (fun a => acceptsRank a.origin i)).length = w) :
    total (fun a => a.eligible.length) rows = 2*(v*w) := by
  calc
    total (fun a => a.eligible.length) rows =
        total (fun a => total (fun i => if acceptsRank a.origin i then 1 else 0) physical) rows := by
      apply total_ext
      intro a ha
      rw [eligible a ha, filter_length]
    _ = total (fun i => total (fun a => if acceptsRank a.origin i then 1 else 0) rows) physical :=
      total_transpose rows physical _
    _ = total (fun _ => w) physical := by
      apply total_ext
      intro i hi
      simpa only [filter_length] using frequency i hi
    _ = 2*(v*w) := by rw [total_const, H, Nat.mul_assoc]

/-- Some origin attains the rounded-up average when every member of an arbitrary
finite inventory occurs at exactly the same number of origins. -/
theorem finite_origin_mean (rows : List Arc) (vs : List Nat) (acceptsRank : Nat → Nat → Bool)
    (q w : Nat) (hq : 0<q) (hlen : rows.length=q)
    (eligible : ∀ a∈rows, a.eligible=vs.filter (acceptsRank a.origin))
    (frequency : ∀ i∈vs, (rows.filter fun a => acceptsRank a.origin i).length=w) :
    ∃ a∈rows, (vs.length*w+q-1)/q ≤ a.eligible.length := by
  have incidences : total (fun a => a.eligible.length) rows = vs.length*w := by
    calc
      _ = total (fun a => total (fun i => if acceptsRank a.origin i then 1 else 0) vs) rows := by
        apply total_ext
        intro a ha
        rw [eligible a ha,filter_length]
      _ = total (fun i => total (fun a => if acceptsRank a.origin i then 1 else 0) rows) vs :=
        total_transpose rows vs _
      _ = total (fun _ => w) vs := by
        apply total_ext
        intro i hi
        simpa only [filter_length] using frequency i hi
      _ = _ := total_const vs w
  have hex : ∃ a∈rows, ∀ b∈rows, b.eligible.length≤a.eligible.length := by
    cases rows with
    | nil => simp at hlen; omega
    | cons a rs => exact maximal _ a rs
  obtain ⟨a,ha,hmax⟩ := hex
  have hs := total_le (fun b => b.eligible.length) rows a.eligible.length hmax
  rw [incidences,hlen] at hs
  refine ⟨a,ha,(Nat.div_le_iff_le_mul hq).2 ?_⟩
  rw [Nat.mul_comm a.eligible.length q]
  omega

/-- Each occurrence retains its origin and both actual endpoints. -/
def occurrences (rows : List Arc) : List (Nat × Edge) :=
  rows.flatMap fun a => a.bad.map fun e => (a.origin,e)

private theorem occurrences_length (rows : List Arc) :
    (occurrences rows).length = total (fun a => a.bad.length) rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [occurrences, List.flatMap_cons, List.length_append, List.length_map, total] at *
    rw [ih]

private theorem map_distinct {α : Type} (xs : List α) (f : α → Nat)
    (hd : xs.Nodup) (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact hx ((inj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self he) ▸ hy)

private theorem length_subset (xs ys : List Nat) (hd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hy := sub x List.mem_cons_self
    have hl := List.length_erase_of_mem hy
    have hn := ih (ys.erase x) ht (by
      intro a ha
      apply (List.mem_erase_of_ne _).mpr (sub a (List.mem_cons_of_mem _ ha))
      intro he
      exact hx (he ▸ ha))
    have hp : ys.length > 0 := List.length_pos_of_mem hy
    simp only [List.length_cons]
    omega

private def slotList : Nat → List Nat
  | 0 => []
  | m+1 => m::slotList m

private theorem slots_length (m : Nat) : (slotList m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [slotList, List.length_cons, ih]

private theorem mem_slots {i m : Nat} (h : i<m) : i ∈ slotList m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : i=m
    · exact he ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- A slot injection on listed occurrences bounds their total count; the code may
be defined arbitrarily on pairs that are not bad occurrences. -/
theorem terminal_edge_incidences (rows : List Arc) (m : Nat) (code : Nat × Edge → Nat)
    (noRepeats : (occurrences rows).Nodup)
    (bound : ∀ x ∈ occurrences rows, code x < m)
    (inj : ∀ x ∈ occurrences rows, ∀ y ∈ occurrences rows, code x = code y → x=y) :
    total (fun a => a.bad.length) rows ≤ m := by
  have h := length_subset ((occurrences rows).map code) (slotList m)
    (map_distinct _ _ noRepeats inj) (by
      intro z hz
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hz
      exact he ▸ mem_slots (bound x hx))
  simpa only [List.length_map, slots_length, occurrences_length] using h

/-- Application to an arc mask and a bounded injection of bad-edge occurrences.
The result is an actual list of precisely k distinct eligible ranks at one origin. -/
theorem select_exact_quota (p v w n k : Nat) (hp : 0<p) (rows : List Arc)
    (origins : rows.length=2*p) (physical : List Nat) (H : physical.length=2*v)
    (acceptsRank : Nat → Nat → Bool)
    (eligible : ∀ a ∈ rows, a.eligible = physical.filter (acceptsRank a.origin))
    (frequency : ∀ i ∈ physical, (rows.filter (fun a => acceptsRank a.origin i)).length = w)
    (code : Nat × Edge → Nat) (noRepeats : (occurrences rows).Nodup)
    (bound : ∀ x ∈ occurrences rows, code x < 2*(n*n))
    (inj : ∀ x ∈ occurrences rows, ∀ y ∈ occurrences rows, code x = code y → x=y)
    (quota : k ≤ (v*w-n*n+(p-1))/p) :
    ∃ a ∈ rows, ∃ chosen : List Nat, chosen.length=k ∧ chosen.Nodup ∧
      (∀ x ∈ chosen, x ∈ a.eligible) ∧
      (∀ e ∈ a.bad, ¬(e.1 ∈ chosen ∧ e.2 ∈ chosen)) := by
  obtain ⟨a, ha, hd, sub, safe, cnt⟩ := terminal_selection p v w n hp rows origins
    (terminal_vertex_incidences rows physical acceptsRank v w H eligible frequency)
    (terminal_edge_incidences rows _ code noRepeats bound inj)
  exact ⟨a, ha, (survivors a).take k, List.length_take_of_le (Nat.le_trans quota cnt),
    List.Nodup.sublist (List.take_sublist _ _) hd, fun x hx => sub x (List.mem_of_mem_take hx),
    fun e he hh => safe e he ⟨List.mem_of_mem_take hh.1, List.mem_of_mem_take hh.2⟩⟩

end Erdos39.ArcOriginSelection
  | nil => simp [total]
  | cons a xs ih => simp only [total, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem total_plus {α : Type} (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [total, ih]
    omega

private theorem total_transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total (fun x => total (f x) ys) xs = total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp only [total, total_const, Nat.mul_zero]
  | cons a xs ih =>
    rw [total, ih]
    exact (total_plus ys (f a) (fun y => total (fun x => f x y) xs)).symm

private theorem filter_length {α : Type} (xs : List α) (f : α → Bool) :
    (xs.filter f).length = total (fun x => if f x then 1 else 0) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [h, total, ih, Nat.add_comm]

/-- If each of the 2v physical lifts is eligible at w origins, counting the actual
Boolean incidences in either order gives the required vertex numerator. -/
theorem terminal_vertex_incidences (rows : List Arc) (physical : List Nat)
    (acceptsRank : Nat → Nat → Bool) (v w : Nat) (H : physical.length = 2*v)
    (eligible : ∀ a ∈ rows, a.eligible = physical.filter (acceptsRank a.origin))
    (frequency : ∀ i ∈ physical, (rows.filter (fun a => acceptsRank a.origin i)).length = w) :
    total (fun a => a.eligible.length) rows = 2*(v*w) := by
  calc
    total (fun a => a.eligible.length) rows =
        total (fun a => total (fun i => if acceptsRank a.origin i then 1 else 0) physical) rows := by
      apply total_ext
      intro a ha
      rw [eligible a ha, filter_length]
    _ = total (fun i => total (fun a => if acceptsRank a.origin i then 1 else 0) rows) physical :=
      total_transpose rows physical _
    _ = total (fun _ => w) physical := by
      apply total_ext
      intro i hi
      simpa only [filter_length] using frequency i hi
    _ = 2*(v*w) := by rw [total_const, H, Nat.mul_assoc]

/-- Each occurrence retains its origin and both actual endpoints. -/
def occurrences (rows : List Arc) : List (Nat × Edge) :=
  rows.flatMap fun a => a.bad.map fun e => (a.origin,e)

private theorem occurrences_length (rows : List Arc) :
    (occurrences rows).length = total (fun a => a.bad.length) rows := by
  induction rows with
  | nil => rfl
  | cons a rows ih =>
    simp only [occurrences, List.flatMap_cons, List.length_append, List.length_map, total] at *
    rw [ih]

private theorem map_distinct {α : Type} (xs : List α) (f : α → Nat)
    (hd : xs.Nodup) (inj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    apply List.nodup_cons.mpr
    refine ⟨?_, ih ht (fun a ha b hb => inj a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact hx ((inj y (List.mem_cons_of_mem _ hy) x List.mem_cons_self he) ▸ hy)

private theorem length_subset (xs ys : List Nat) (hd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.nodup_cons.mp hd
    have hy := sub x List.mem_cons_self
    have hl := List.length_erase_of_mem hy
    have hn := ih (ys.erase x) ht (by
      intro a ha
      apply (List.mem_erase_of_ne _).mpr (sub a (List.mem_cons_of_mem _ ha))
      intro he
      exact hx (he ▸ ha))
    have hp : ys.length > 0 := List.length_pos_of_mem hy
    simp only [List.length_cons]
    omega

private def slotList : Nat → List Nat
  | 0 => []
  | m+1 => m::slotList m

private theorem slots_length (m : Nat) : (slotList m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [slotList, List.length_cons, ih]

private theorem mem_slots {i m : Nat} (h : i<m) : i ∈ slotList m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases he : i=m
    · exact he ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

/-- A slot injection on listed occurrences bounds their total count; the code may
be defined arbitrarily on pairs that are not bad occurrences. -/
theorem terminal_edge_incidences (rows : List Arc) (m : Nat) (code : Nat × Edge → Nat)
    (noRepeats : (occurrences rows).Nodup)
    (bound : ∀ x ∈ occurrences rows, code x < m)
    (inj : ∀ x ∈ occurrences rows, ∀ y ∈ occurrences rows, code x = code y → x=y) :
    total (fun a => a.bad.length) rows ≤ m := by
  have h := length_subset ((occurrences rows).map code) (slotList m)
    (map_distinct _ _ noRepeats inj) (by
      intro z hz
      obtain ⟨x, hx, he⟩ := List.mem_map.mp hz
      exact he ▸ mem_slots (bound x hx))
  simpa only [List.length_map, slots_length, occurrences_length] using h

/-- Application to an arc mask and a bounded injection of bad-edge occurrences.
The result is an actual list of precisely k distinct eligible ranks at one origin. -/
theorem select_exact_quota (p v w n k : Nat) (hp : 0<p) (rows : List Arc)
    (origins : rows.length=2*p) (physical : List Nat) (H : physical.length=2*v)
    (acceptsRank : Nat → Nat → Bool)
    (eligible : ∀ a ∈ rows, a.eligible = physical.filter (acceptsRank a.origin))
    (frequency : ∀ i ∈ physical, (rows.filter (fun a => acceptsRank a.origin i)).length = w)
    (code : Nat × Edge → Nat) (noRepeats : (occurrences rows).Nodup)
    (bound : ∀ x ∈ occurrences rows, code x < 2*(n*n))
    (inj : ∀ x ∈ occurrences rows, ∀ y ∈ occurrences rows, code x = code y → x=y)
    (quota : k ≤ (v*w-n*n+(p-1))/p) :
    ∃ a ∈ rows, ∃ chosen : List Nat, chosen.length=k ∧ chosen.Nodup ∧
      (∀ x ∈ chosen, x ∈ a.eligible) ∧
      (∀ e ∈ a.bad, ¬(e.1 ∈ chosen ∧ e.2 ∈ chosen)) := by
  obtain ⟨a, ha, hd, sub, safe, cnt⟩ := terminal_selection p v w n hp rows origins
    (terminal_vertex_incidences rows physical acceptsRank v w H eligible frequency)
    (terminal_edge_incidences rows _ code noRepeats bound inj)
  exact ⟨a, ha, (survivors a).take k, List.length_take_of_le (Nat.le_trans quota cnt),
    List.Nodup.sublist (List.take_sublist _ _) hd, fun x hx => sub x (List.mem_of_mem_take hx),
    fun e he hh => safe e he ⟨List.mem_of_mem_take hh.1, List.mem_of_mem_take hh.2⟩⟩

end Erdos39.ArcOriginSelection
