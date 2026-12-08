import E19Packed
import Init.Data.Nat.Bitwise.Lemmas

/-! Check the used vertices of each color once per line. -/
namespace E19Packed.Fast

abbrev Row := Nat × Nat
def mark (used : Nat → Nat) (a : Row) (c : Nat) :=
  if c = a.2 then used c ||| a.1 else used c

def scan (limit : Nat) : List Row → (Nat → Nat) → Bool
  | [],_ => true
  | a :: xs,used =>
    decide (a.2 < limit) && ((used a.2 &&& a.1) == 0) && scan limit xs (mark used a)

theorem scan_spec (limit : Nat) (xs : List Row) (used : Nat → Nat)
    (ok : scan limit xs used = true) :
    (∀ a ∈ xs, a.2 < limit ∧ (used a.2 &&& a.1) = 0) ∧
      (∀ a ∈ xs, ∀ b ∈ xs, a.2 = b.2 → a.1 ≠ b.1 → (a.1 &&& b.1) = 0) := by
  induction xs generalizing used with
  | nil => simp
  | cons a xs ih =>
    have allFacts : a.2 < limit ∧ (used a.2 &&& a.1) = 0 ∧ scan limit xs (mark used a) = true := by
      simpa only [scan,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using ok
    obtain ⟨bounds,conflicts⟩ := ih (mark used a) allFacts.2.2
    have splitMask (b : Row) (hb : b ∈ xs) (same : b.2 = a.2) :
        (used b.2 &&& b.1) = 0 ∧ (a.1 &&& b.1) = 0 := by
      have previously := (bounds b hb).2
      change (mark used a b.2 &&& b.1) = 0 at previously
      rw [mark,if_pos same,Nat.and_or_distrib_right] at previously
      exact Nat.or_eq_zero_iff.mp previously
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with eq | rest
      · subst b
        exact ⟨allFacts.1,allFacts.2.1⟩
      · refine ⟨(bounds b rest).1,?_⟩
        by_cases same : b.2 = a.2
        · exact (splitMask b rest same).1
        · simpa only [mark,if_neg same] using (bounds b rest).2
    · intro b hb c hc same diff
      rcases List.mem_cons.mp hb with eq | restB
      · subst b
        rcases List.mem_cons.mp hc with eq | restC
        · subst c
          exact (diff rfl).elim
        · exact (splitMask c restC same.symm).2
      · rcases List.mem_cons.mp hc with eq | restC
        · subst c
          rw [Nat.and_comm]
          exact (splitMask b restB same).2
        · exact conflicts b restB c restC same diff

def quick (limit : Nat) (r : List Nat × Nat) : Bool :=
  scan limit (unpack (keys r.1) r.2) (fun _ => 0)

private theorem unpack_keys (ks : List Nat) (code : Nat) : (unpack ks code).map Prod.fst = ks := by
  induction ks generalizing code with
  | nil => rfl
  | cons a rest ih => simp only [unpack,List.map_cons,ih]

theorem quick_sound (limit : Nat) (r : List Nat × Nat) (ok : quick limit r = true) :
    good limit r = true := by
  let rows := unpack (keys r.1) r.2
  obtain ⟨bound,pairwise⟩ := scan_spec limit rows (fun _ => 0) ok
  have rowKeys : rows.map Prod.fst = keys r.1 := unpack_keys _ _
  have present : r.1.all (fun m => (rows.map Prod.fst).contains m) = true := by
    apply List.all_eq_true.mpr
    intro m hm
    apply List.contains_iff_mem.mpr
    rw [rowKeys]
    exact List.mem_append_left _ hm
  have pairs : (List.range 13).all (fun i => (List.range i).all fun j =>
      let edge := 2^i + 2^j
      r.1.any (fun m => (m &&& edge) == edge) || (rows.map Prod.fst).contains edge) = true := by
    apply List.all_eq_true.mpr
    intro i hi
    apply List.all_eq_true.mpr
    intro j hj
    let edge := 2^i + 2^j
    by_cases inside : r.1.any (fun m => (m &&& edge) == edge) = true
    · exact Bool.or_eq_true_iff.mpr (Or.inl inside)
    · apply Bool.or_eq_true_iff.mpr
      right
      apply List.contains_iff_mem.mpr
      rw [rowKeys]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨i,hi,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,?_⟩⟩
      simpa only [Bool.not_eq_true'] using (Bool.eq_false_iff.mpr inside)
  have valid : rows.all (fun a => decide (a.2 < limit) && rows.all fun b =>
      a.1 == b.1 || a.2 != b.2 || (a.1 &&& b.1) == 0) = true := by
    apply List.all_eq_true.mpr
    intro a ha
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true (bound a ha).1,List.all_eq_true.mpr ?_⟩
    intro b hb
    by_cases sameMask : a.1 = b.1
    · simp [sameMask]
    · by_cases sameColor : a.2 = b.2
      · simp [sameColor,pairwise a ha b hb sameColor sameMask]
      · simp [sameColor]
  change ((_ && _ && _) = true)
  simpa only [Bool.and_eq_true,and_assoc] using And.intro present (And.intro pairs valid)

theorem all_good (limit : Nat) (rs : List (List Nat × Nat))
    (h : rs.all (quick limit) = true) : rs.all (good limit) = true :=
  List.all_eq_true.mpr fun r hr => quick_sound limit r (List.all_eq_true.mp h r hr)

end E19Packed.Fast
#print axioms E19Packed.Fast.quick_sound
