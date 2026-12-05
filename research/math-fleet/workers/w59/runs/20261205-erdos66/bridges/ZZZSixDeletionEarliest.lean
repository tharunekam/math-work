import ZZWitness4382

/-! A six-deletion obstruction for the H4382 donor, with arbitrary insertions.
At row 3374, thirty-four tight ceilings leave exactly fourteen possible ordered
pairs. Hence 3348 and 3355 are forced, and already exceed the ceiling at 3385. -/

open AdditiveCombinatorics Finset

namespace Erdos66Certificates.SixDeletionEarliest

def removed : Finset ℕ := {2883, 3070, 3127, 3340, 3616, 3900}

def retained : Finset ℕ := Witness4382.support \ removed

private def mask : ℕ := 0x300000004001400000008080000000040002000100080000800800000002800400000001000088000008000800000000200040200000020000000000800000100000042000000000040000000050200000002008000000008000800100000000080004000000000200020001000000080000000000040002000000080080000000082000000040800000000080800000000024000000010000000002000000100000001000000800000080000400002080000001010000200080000000000800000100010010000004000004002040000000900000000400004000020000800020008000000c000000000800000020180001000000110200010000200000010040002004000020410000000080080000080002000008400004040002400010100280800001010000100000210000000200040008040000008220000000100200000008010010000020010000002000000020401000001220040000480008000080003000002400040010000800000000080000044020000010020000000420100000410040008200801004000810040002800800200801200000004004008008004100080200002010004000030000a00010000c00200012000002010200000008c000040088000200804020000808040800101080400100820100840002080400c00120800088400003008004802800000c04400100200a002008410200200821810000200c6004001200820408a000880680a1002260414180084000011ff7ffffff4

private def blockingRow (i : Fin 34) : ℕ :=
  (#[823, 1310, 1500, 1693, 2091, 2308, 2511, 2595, 2642, 2754, 2771, 2811, 2813, 2839, 2871, 3063, 3111, 3178, 3230, 3325, 3341, 3428, 3437, 3533, 3551, 3659, 3661, 3676, 3942, 4084, 4145, 4193, 4223, 4377] : Array ℕ)[i.val]!

private def firsts : Finset ℕ :=
  {19, 26, 37, 327, 461, 574, 1545, 1829, 2800, 2913, 3047, 3337, 3348, 3355}

private abbrev permitted (x : ℕ) : Prop :=
  x ∉ removed ∧ (mask.testBit x = true ∨
    ∀ i : Fin 34, x ≤ blockingRow i → mask.testBit (blockingRow i-x) = false)

private def cap (n : ℕ) : ℕ :=
  let k := (n+1).log2
  2*k + 2*(Nat.sqrt (k-1)+1)

private def old (n : ℕ) : ℕ :=
  (retained.filter fun x => x ≤ n ∧ mask.testBit (n-x) = true).card

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem mask_blocks : ∀ a : Fin 69, ∀ b : Fin 64,
    64*a.val+b.val ∈ retained ↔ mask.testBit (64*a.val+b.val) = true := by decide +kernel

private theorem mem_mask (x : ℕ) (hx : x ≤ 4382) : x ∈ retained ↔ mask.testBit x = true := by
  let a : Fin 69 := ⟨x/64, by omega⟩
  let b : Fin 64 := ⟨x%64, by omega⟩
  have he : 64*a.val+b.val = x := by dsimp [a,b]; omega
  have h := mask_blocks a b
  rwa [he] at h

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem tight : ∀ i : Fin 34, 64 ≤ blockingRow i ∧ blockingRow i ≤ 4382 ∧
    cap (blockingRow i) < old (blockingRow i)+2 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem pair_blocks : ∀ a : Fin 53, ∀ b : Fin 64,
    let x := 64*a.val+b.val
    x ≤ 3374 → permitted x → permitted (3374-x) → x ∈ firsts := by decide +kernel

private theorem first_of_pair (x : ℕ) (hx : x ≤ 3374)
    (hx₁ : permitted x) (hx₂ : permitted (3374-x)) : x ∈ firsts := by
  let a : Fin 53 := ⟨x/64, by omega⟩
  let b : Fin 64 := ⟨x%64, by omega⟩
  have he : 64*a.val+b.val = x := by dsimp [a,b]; omega
  have h : 64*a.val+b.val ≤ 3374 → permitted (64*a.val+b.val) →
      permitted (3374-(64*a.val+b.val)) → 64*a.val+b.val ∈ firsts := pair_blocks a b
  rw [he] at h
  exact h hx hx₁ hx₂

/-- A distinct mixed pair and its reverse contribute two new representations. -/
private theorem gain {B A : Set ℕ} {x b n : ℕ} (sub : B ⊆ A)
    (hx : x ∈ A) (hnew : x ∉ B) (hb : b ∈ B) (hs : x+b=n) :
    sumRep B n + 2 ≤ sumRep A n := by
  classical
  let hits (S : Set ℕ) := (Finset.HasAntidiagonal.antidiagonal n).filter
    fun p => p.1∈S ∧ p.2∈S
  have hc (S : Set ℕ) : (hits S).card = sumRep S n := by simp only [hits, sumRep_def]
  have hold : hits B ⊆ hits A := by
    intro p hp
    obtain ⟨hd,h₁,h₂⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hd,sub h₁,sub h₂⟩
  have hp : (x,b) ∈ hits A := Finset.mem_filter.mpr
    ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr hs,hx,sub hb⟩
  have hq : (b,x) ∈ hits A := Finset.mem_filter.mpr
    ⟨Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change b+x=n; omega),sub hb,hx⟩
  have hq₀ : (b,x) ∉ hits B := fun h => hnew (Finset.mem_filter.mp h).2.2
  have hp₀ : (x,b) ∉ insert (b,x) (hits B) := by
    intro h
    rcases Finset.mem_insert.mp h with he | hmem
    · have hab : x=b := congrArg Prod.fst he
      exact hnew (hab.symm ▸ hb)
    · exact hnew (Finset.mem_filter.mp hmem).2.1
  have hsub : insert (x,b) (insert (b,x) (hits B)) ⊆ hits A := by
    intro p h
    rcases Finset.mem_insert.mp h with h | h
    · subst p
      exact hp
    · rcases Finset.mem_insert.mp h with h | h
      · subst p
        exact hq
      · exact hold h
  have h := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hp₀, Finset.card_insert_of_notMem hq₀] at h
  simp only [hc] at h
  omega

open scoped Classical in
private theorem first_indices (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((range (n+1)).filter fun x => x∈A ∧ n-x∈A).card := by
  classical
  rw [sumRep_def]
  refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hd,ha,hb⟩ := Finset.mem_filter.mp hp
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
    have he : n-p.1 = p.2 := by omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),ha,he.symm ▸ hb⟩
  · rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
    have hs : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
    have ht : c+d=n := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hq).1
    change a=c at he
    exact Prod.ext he (by change b=d; omega)
  · intro x hx
    obtain ⟨hr,ha,hb⟩ := Finset.mem_filter.mp hx
    have hn := Finset.mem_range.mp hr
    refine ⟨(x,n-x), Finset.mem_filter.mpr ⟨?_,ha,hb⟩,rfl⟩
    exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change x+(n-x)=n; omega)

private theorem permitted_of_member {A : Set ℕ} (keeps : (retained : Set ℕ) ⊆ A)
    (gone : ∀ d ∈ removed, d ∉ A)
    (rows : ∀ n, 64 ≤ n → n ≤ 4382 → dyadicRow n (sumRep A n))
    {x : ℕ} (hxle : x ≤ 3374) (hx : x ∈ A) : permitted x := by
  refine ⟨fun h => gone x h hx, ?_⟩
  by_cases hbase : x ∈ retained
  · exact Or.inl ((mem_mask x (by omega)).mp hbase)
  right
  intro i hxi
  obtain ⟨hl,hu,htight⟩ := tight i
  cases he : mask.testBit (blockingRow i-x) with
  | false => rfl
  | true =>
    exfalso
    have hm : blockingRow i-x ∈ retained :=
      (mem_mask _ ((Nat.sub_le _ _).trans hu)).mpr he
    have hlarger := gain keeps hx hbase hm (by omega : x+(blockingRow i-x)=blockingRow i)
    have ho : sumRep (retained : Set ℕ) (blockingRow i) = old (blockingRow i) :=
      sumRep_finset_row_mask retained _ mask (fun j hj => mem_mask j (hj.trans hu))
    have hcap : sumRep A (blockingRow i) ≤ cap (blockingRow i) := by
      simpa only [cap, Nat.log2_eq_log_two] using (rows (blockingRow i) hl hu).2
    omega

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
/-- The six listed donor deletions admit no completion, regardless of how many
other natural numbers are inserted. -/
theorem impossible (A : Set ℕ) (keeps : (retained : Set ℕ) ⊆ A)
    (gone : ∀ d ∈ removed, d ∉ A) :
    ¬ ∀ n, 64 ≤ n → n ≤ 4382 → dyadicRow n (sumRep A n) := by
  classical
  intro rows
  let pairs := ((range (3374+1)).filter fun x => x∈A ∧ 3374-x∈A)
  have represented : sumRep A 3374 = pairs.card := first_indices A 3374
  have restricted : pairs ⊆ firsts := by
    intro x hx
    obtain ⟨hr,h₁,h₂⟩ := Finset.mem_filter.mp hx
    have hb : x ≤ 3374 := by have h := Finset.mem_range.mp hr; omega
    exact first_of_pair x hb (permitted_of_member keeps gone rows hb h₁)
      (permitted_of_member keeps gone rows (Nat.sub_le _ _) h₂)
  have hrow := (rows 3374 (by decide) (by decide)).1
  have hnum : 2*Nat.log 2 (3374+1) = 22 ∧
      2*(Nat.sqrt (Nat.log 2 (3374+1)-1)+1) = 8 := by decide +kernel
  rw [hnum.1,hnum.2] at hrow
  have forced (x : ℕ) (hm : x ∈ firsts) : x ∈ A := by
    by_contra hn
    have sub : pairs ⊆ firsts.erase x := by
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, restricted hy⟩
      intro he
      subst y
      exact hn (Finset.mem_filter.mp hy).2.1
    have hc := Finset.card_le_card sub
    have hs : firsts.card=14 := by decide +kernel
    rw [Finset.card_erase_of_mem hm, hs] at hc
    omega
  let enlarged := insert 3348 (insert 3355 retained)
  have sub : (enlarged : Set ℕ) ⊆ A := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · subst x
      exact forced _ (by decide +kernel)
    · rcases Finset.mem_insert.mp h with h | h
      · subst x
        exact forced _ (by decide +kernel)
      · exact keeps h
  have actual : sumRep (enlarged : Set ℕ) 3385 = 32 := by
    rw [sumRep_finset_row]
    dsimp only [enlarged]
    decide +kernel
  have hm := sumRep_mono_set sub 3385
  have hu := (rows 3385 (by decide) (by decide)).2
  have hnum : 2*Nat.log 2 (3385+1)+2*(Nat.sqrt (Nat.log 2 (3385+1)-1)+1) = 30 := by decide +kernel
  rw [hnum] at hu
  omega

end Erdos66Certificates.SixDeletionEarliest

#print axioms Erdos66Certificates.SixDeletionEarliest.impossible
