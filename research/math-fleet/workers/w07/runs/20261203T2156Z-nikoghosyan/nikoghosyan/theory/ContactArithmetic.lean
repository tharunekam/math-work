import Mathlib

namespace Nikoghosyan.Contacts

structure Contact where
  pos : ℕ
  wt : ℕ
  color : Bool
  deriving DecidableEq

def flip (x y : Contact) : ℕ := if x.color = y.color then 0 else 1

def step (k : ℕ) (x y : Contact) : ℕ := x.wt + y.wt + k * flip x y

def lastFrom (x : Contact) : List Contact → Contact
  | [] => x
  | y :: ys => lastFrom y ys

/-- Bounds on the ordinary gaps in the order along the original path. -/
def Forward (k : ℕ) (x : Contact) : List Contact → Prop
  | [] => True
  | y :: ys => x.pos + step k x y ≤ y.pos ∧ Forward k y ys

def total (xs : List Contact) : ℕ := (xs.map Contact.wt).sum

/-- The cost from x through the listed internal contacts to z. -/
def cost (k : ℕ) (x : Contact) : List Contact → Contact → ℕ
  | [], z => step k x z
  | y :: ys, z => step k x y + cost k y ys z

def changes (x : Contact) : List Contact → Contact → ℕ
  | [], z => flip x z
  | y :: ys, z => flip x y + changes y ys z

theorem cost_eq (k : ℕ) (x : Contact) (xs : List Contact) (z : Contact) :
    cost k x xs z = x.wt + z.wt + 2 * total xs + k * changes x xs z := by
  induction xs generalizing x with
  | nil => simp [cost, step, total, changes]
  | cons y ys ih =>
    simp only [cost, step, changes, total, List.map_cons, List.sum_cons]
    rw [ih]
    unfold total
    ring

theorem forward_cost (k n : ℕ) (x : Contact) (xs : List Contact) (z : Contact)
    (hf : Forward k x xs)
    (hw : (lastFrom x xs).pos + step k (lastFrom x xs) z ≤ z.pos + n) :
    x.pos + cost k x xs z ≤ z.pos + n := by
  induction xs generalizing x with
  | nil => simpa [cost, lastFrom] using hw
  | cons y ys ih =>
    obtain ⟨hxy, hy⟩ := hf
    have less := ih y hy (by simpa [lastFrom] using hw)
    simp only [cost]
    omega

theorem flip_triangle (x y z : Contact) : flip x z ≤ flip x y + flip y z := by
  rcases x with ⟨i,w,a⟩
  rcases y with ⟨j,v,b⟩
  rcases z with ⟨l,u,c⟩
  cases a <;> cases b <;> cases c <;> norm_num [flip]

theorem changes_ge_flip (x : Contact) (xs : List Contact) (z : Contact) :
    flip x z ≤ changes x xs z := by
  induction xs generalizing x with
  | nil => simp [changes]
  | cons y ys ih =>
    exact (flip_triangle x y z).trans (Nat.add_le_add_left (ih y) _)

theorem changes_via (x : Contact) (xs : List Contact) (z v : Contact)
    (hv : v ∈ x :: xs) : flip x v + flip v z ≤ changes x xs z := by
  induction xs generalizing x with
  | nil =>
    simp only [List.mem_singleton] at hv
    subst v
    simp [changes, flip]
  | cons y ys ih =>
    rcases List.mem_cons.mp hv with rfl | h
    · simpa [flip] using changes_ge_flip v (y :: ys) z
    · have ht := flip_triangle x y v
      have hy := ih y h
      simp only [changes]
      omega

/-- The doubled sum of contact weights plus the actual color-change cost is
at most the length of the original path plus one. -/
theorem weighted_cycle (k p : ℕ) (x : Contact) (xs : List Contact)
    (hf : Forward k x xs)
    (hw : (lastFrom x xs).pos + step k (lastFrom x xs) x ≤ x.pos + (p+1)) :
    2 * total (x :: xs) + k * changes x xs x ≤ p+1 := by
  have h := forward_cost k (p+1) x xs x hf hw
  rw [cost_eq] at h
  simp only [total, List.map_cons, List.sum_cons] at h ⊢
  omega

/-- If both colors occur in cyclic order there are at least two transitions. -/
theorem mixed_weighted_cycle (k p : ℕ) (x : Contact) (xs : List Contact)
    (hf : Forward k x xs)
    (hw : (lastFrom x xs).pos + step k (lastFrom x xs) x ≤ x.pos + (p+1))
    (mixed : ∃ v ∈ x :: xs, v.color ≠ x.color) :
    2 * total (x :: xs) + 2 * k ≤ p+1 := by
  obtain ⟨v,hv,hc⟩ := mixed
  have hc' : x.color ≠ v.color := Ne.symm hc
  have h := changes_via x xs x v hv
  simp [flip, hc, hc'] at h
  have hmul : 2*k ≤ k*changes x xs x := by
    simpa [Nat.mul_comm] using Nat.mul_le_mul_left k h
  exact (Nat.add_le_add_left hmul _).trans (weighted_cycle k p x xs hf hw)

/-- Numeric conclusion when a leg of length at least two has a foreign
tip-neighbor contact. The B contacts include its base. -/
theorem long_mixed_degree (p l deg b foreign : ℕ) (hl : 2 ≤ l)
    (hd : deg ≤ l+foreign)
    (hg : 2*(foreign+b+1)+2*(l-1) ≤ p+1) : deg+b ≤ p := by omega

theorem long_sole_degree (p l deg b : ℕ) (hd : deg ≤ l)
    (hleg : 2*l ≤ p) (hg : 2*b ≤ p) : deg+b ≤ p := by omega

theorem unit_degree (p deg b : ℕ) (hg : 2*deg ≤ p+1)
    (hb : b+1 ≤ deg) : deg+b ≤ p := by omega


private theorem step_comm (k : ℕ) (x y : Contact) : step k x y = step k y x := by
  simp [step, flip, eq_comm, Nat.add_comm]

private theorem lastFrom_mem (x : Contact) (xs : List Contact) : lastFrom x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [lastFrom]
  | cons y ys ih => exact List.mem_cons_of_mem _ (ih y)

private theorem forward_of_pairs (k : ℕ) (x : Contact) (xs : List Contact)
    (hs : (x :: xs).Pairwise (fun a b => a.pos < b.pos))
    (hg : ∀ a ∈ x :: xs, ∀ b ∈ x :: xs, a.pos < b.pos → a.pos + step k a b ≤ b.pos) :
    Forward k x xs := by
  induction xs generalizing x with
  | nil => trivial
  | cons y ys ih =>
    have hx := List.pairwise_cons.mp hs
    refine ⟨hg x (by simp) y (by simp) (hx.1 y (by simp)), ih y hx.2 ?_⟩
    exact fun a ha b hb => hg a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)

private theorem cycle_of_pairs (k p : ℕ) (cs : List Contact) (hn : 2 ≤ cs.length)
    (hs : cs.Pairwise (fun a b => a.pos < b.pos))
    (hg : ∀ a ∈ cs, ∀ b ∈ cs, a.pos < b.pos →
      a.pos + step k a b ≤ b.pos ∧ b.pos + step k a b ≤ a.pos + (p+1)) :
    2 * total cs ≤ p+1 ∧
    (∀ a ∈ cs, ∀ b ∈ cs, a.color ≠ b.color → 2 * total cs + 2*k ≤ p+1) := by
  rcases cs with _ | ⟨x, _ | ⟨y,ys⟩⟩
  · simp at hn
  · simp at hn
  have hf := forward_of_pairs k x (y :: ys) hs (fun a ha b hb h => (hg a ha b hb h).1)
  let z := lastFrom x (y :: ys)
  have hz : z ∈ y :: ys := lastFrom_mem y ys
  have hlt : x.pos < z.pos := (List.pairwise_cons.mp hs).1 z hz
  have hw : z.pos + step k z x ≤ x.pos + (p+1) := by
    rw [step_comm]
    exact (hg x (by simp) z (List.mem_cons_of_mem _ hz) hlt).2
  constructor
  · have h := weighted_cycle k p x (y :: ys) hf hw
    omega
  · intro a ha b hb hab
    apply mixed_weighted_cycle k p x (y :: ys) hf hw
    by_cases ha' : a.color = x.color
    · exact ⟨b,hb, fun h => hab (ha'.trans h.symm)⟩
    · exact ⟨a,ha,ha'⟩

/-- Sum the detour constraints by sorting the finite set of contact indices.
The second inequality for each pair is the wrap bound from the two path ends. -/
theorem finset_gap_bounds {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (pos wt : ι → ℕ) (col : ι → Bool) (k p : ℕ)
    (hn : 2 ≤ S.card) (hpos : StrictMono pos)
    (hg : ∀ a ∈ S, ∀ b ∈ S, a < b →
      let d := wt a + wt b + (if col a = col b then 0 else k)
      pos a + d ≤ pos b ∧ pos b + d ≤ pos a + (p+1)) :
    2 * (∑ i ∈ S, wt i) ≤ p+1 ∧
    (∀ a ∈ S, ∀ b ∈ S, col a ≠ col b → 2*(∑ i ∈ S, wt i)+2*k ≤ p+1) := by
  classical
  let label : ι → Contact := fun i => ⟨pos i,wt i,col i⟩
  let cs := (S.sort (· ≤ ·)).map label
  have hm : ∀ x, x ∈ cs ↔ ∃ i ∈ S, label i = x := by
    intro x
    simp [cs]
  have hs : cs.Pairwise (fun a b => a.pos < b.pos) :=
    List.pairwise_map.mpr (S.sortedLT_sort.pairwise.imp (fun h => hpos h))
  have hg' : ∀ a ∈ cs, ∀ b ∈ cs, a.pos < b.pos →
      a.pos + step k a b ≤ b.pos ∧ b.pos + step k a b ≤ a.pos + (p+1) := by
    intro a ha b hb h
    obtain ⟨i,hi,rfl⟩ := (hm _).mp ha
    obtain ⟨j,hj,rfl⟩ := (hm _).mp hb
    have h' := hg i hi j hj (hpos.lt_iff_lt.mp h)
    by_cases he : col i = col j <;> simpa [label,step,flip,he] using h'
  have hw : total cs = ∑ i ∈ S, wt i := by
    have h := Finset.sum_map_toList S wt
    simpa [total, cs, label, List.map_map, Function.comp_def] using
      ((S.sort_perm_toList (· ≤ ·)).map wt).sum_eq.trans h
  have H := cycle_of_pairs k p cs (by simpa [cs] using hn) hs hg'
  rw [hw] at H
  refine ⟨H.1,?_⟩
  intro i hi j hj h
  exact H.2 (label i) ((hm _).mpr ⟨i,hi,rfl⟩) (label j) ((hm _).mpr ⟨j,hj,rfl⟩) h


/-- The single-color bound, covering both a singleton marked base and a longer set.
This version takes the tip's actual degree as the sum of the weights. -/
theorem unit_leg_contact_bound {ι : Type*} [LinearOrder ι] (S : Finset ι)
    (u : ι) (pos wt : ι → ℕ) (p deg b : ℕ) (hu : u ∈ S) (hu1 : wt u = 1)
    (hpos : StrictMono pos) (hp : 1 ≤ p)
    (hdeg : deg = ∑ i ∈ S, wt i) (hb : b+1 ≤ deg)
    (hg : ∀ a ∈ S, ∀ c ∈ S, a<c →
      pos a + (wt a + wt c) ≤ pos c ∧ pos c + (wt a + wt c) ≤ pos a + (p+1)) :
    deg+b ≤ p := by
  classical
  by_cases h : 2 ≤ S.card
  · have g := finset_gap_bounds S pos wt (fun _ => false) 0 p h hpos (by simpa using hg)
    exact unit_degree p deg b (hdeg ▸ g.1) hb
  · have he : ({u} : Finset ι) = S := Finset.eq_of_subset_of_card_le
      (Finset.singleton_subset_iff.mpr hu) (by simpa using (show S.card ≤ 1 by omega))
    rw [← he] at hdeg
    simp only [Finset.sum_singleton, hu1] at hdeg
    omega

/-- Two-color contact inequality for a positive leg of length at least two.
A marks foreign tip contacts. B consists of the trivial bases adjacent to the
first vertex. The anchor is an additional contact of the second color. -/
theorem long_leg_contact_bound {ι : Type*} [LinearOrder ι] (A B : Finset ι)
    (u : ι) (pos wt : ι → ℕ) (p l deg : ℕ)
    (huA : u ∉ A) (huB : u ∉ B) (hAB : Disjoint A B)
    (hpos : StrictMono pos) (hl : 2 ≤ l) (hleg : 2*l ≤ p)
    (hdeg : deg ≤ l + ∑ i ∈ A, wt i)
    (hg : ∀ a ∈ A ∪ insert u B, ∀ b ∈ A ∪ insert u B, a<b →
      let val := fun i => if i ∈ A then wt i else 1
      let col := fun i => decide (i ∈ A)
      let d := val a + val b + if col a = col b then 0 else l-1
      pos a + d ≤ pos b ∧ pos b + d ≤ pos a + (p+1)) :
    deg+B.card ≤ p := by
  classical
  let S := A ∪ insert u B
  let val := fun i => if i ∈ A then wt i else 1
  let col := fun i => decide (i ∈ A)
  have hdis : Disjoint A (insert u B) := by
    apply Finset.disjoint_left.mpr
    intro i hi h
    rcases Finset.mem_insert.mp h with rfl | h
    · exact huA hi
    · exact Finset.disjoint_left.mp hAB hi h
  have htotal : (∑ i ∈ S, val i) = (∑ i ∈ A, wt i) + B.card + 1 := by
    rw [Finset.sum_union hdis]
    have h₁ : (∑ i ∈ A, val i) = ∑ i ∈ A, wt i := by
      apply Finset.sum_congr rfl
      intro i hi
      simp [val,hi]
    have h₂ : (∑ i ∈ insert u B, val i) = (insert u B).card := by
      calc
        _ = ∑ _i ∈ insert u B, 1 := by
          apply Finset.sum_congr rfl
          intro i hi
          have hh : i ∉ A := fun h => Finset.disjoint_left.mp hdis h hi
          simp [val,hh]
        _ = _ := by simp
    rw [h₁,h₂,Finset.card_insert_of_notMem huB]
    omega
  have huS : u ∈ S := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  by_cases ha : A.Nonempty
  · obtain ⟨a,ha⟩ := ha
    have haS : a ∈ S := Finset.mem_union_left _ ha
    have hn : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨a,haS,u,huS,fun h => huA (h ▸ ha)⟩
    have h := (finset_gap_bounds S pos val col (l-1) p hn hpos hg).2 a haS u huS
      (by simp [col,ha,huA])
    rw [htotal] at h
    exact long_mixed_degree _ _ _ _ _ hl hdeg h
  · have hA : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp ha
    have hdeg' : deg ≤ l := by simpa [hA] using hdeg
    by_cases hB : B.Nonempty
    · obtain ⟨b,hb⟩ := hB
      have hbS : b ∈ S := Finset.mem_union_right _ (Finset.mem_insert_of_mem hb)
      have hn : 2 ≤ S.card := Finset.one_lt_card.mpr ⟨b,hbS,u,huS,fun h => huB (h ▸ hb)⟩
      have h := (finset_gap_bounds S pos val col (l-1) p hn hpos hg).1
      rw [htotal] at h
      simp only [hA,Finset.sum_empty,zero_add] at h
      exact long_sole_degree p l deg B.card hdeg' hleg (by omega)
    · have : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      simp only [this,Finset.card_empty,Nat.add_zero]
      omega

end Nikoghosyan.Contacts
