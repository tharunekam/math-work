import Force8191Forest

/-! Geometric estimates over arbitrary finite subsets of the two unbounded
coordinate rectangles for p+1=2^b 41^c C. All numerators are integers. -/
namespace Alternative41RefinedTail
private def band (s n : Nat) : List Nat :=
  match n with
  | 0 => []
  | j+1 => s :: band (s+1) j

private theorem band_mem {x s n : Nat} : x ∈ band s n ↔ s≤x ∧ x<s+n := by
  induction n generalizing s with
  | zero => simp [band]
  | succ j ih => simp only [band,List.mem_cons,ih]; omega

private def S (xs : List Nat) (f : Nat → Nat) := (xs.map f).sum

private theorem pull (xs : List Nat) (k : Nat) (f : Nat → Nat) :
    S xs (fun i => k*f i) = k*S xs f := by
  induction xs with
  | nil => simp [S]
  | cons a xs ih => simpa only [S,List.map_cons,List.sum_cons,Nat.mul_add] using congrArg (k*f a + ·) ih

private theorem map_eq (xs : List Nat) {f g : Nat → Nat} (h : ∀ i ∈ xs, f i = g i) :
    xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,h a (by simp),ih (fun i hi => h i (by simp [hi]))]

private theorem sum_le (xs : List Nat) {f g : Nat → Nat} (h : ∀ i ∈ xs, f i ≤ g i) :
    S xs f ≤ S xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a xs ih => exact Nat.add_le_add (h a (by simp)) (ih (fun i hi => h i (by simp [hi])))

/-- The finite geometric sum stays below its infinite-series bound,
proved without division or a limiting argument. -/
private theorem geometric (q M : Nat) (hq : 2≤q) (f : Nat → Nat) (s n : Nat)
    (cap : ∀ i ∈ band s n, q^i*f i ≤ M) :
    (q-1)*q^s*S (band s n) f ≤ q*M := by
  induction n generalizing s with
  | zero => simp [band,S]
  | succ n ih =>
    have head := cap s (by simp [band])
    have tail := ih (s+1) (fun i hi => cap i (List.mem_cons_of_mem _ hi))
    have rem : ((q-1)*q^s)*S (band (s+1) n) f ≤ M := by
      apply Nat.le_of_mul_le_mul_left (c:=q) _ (by omega)
      calc
        _ = (q-1)*q^(s+1)*S (band (s+1) n) f := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ _ := tail
    change (q-1)*q^s*(f s+S (band (s+1) n) f) ≤ _
    calc
      _ = (q-1)*(q^s*f s)+((q-1)*q^s)*S (band (s+1) n) f := by rw [Nat.mul_add,Nat.mul_assoc (q-1) (q^s) (f s)]
      _ ≤ (q-1)*M+M := Nat.add_le_add (Nat.mul_le_mul_left _ head) rem
      _ = q*M := by rw [← Nat.add_one_mul, show q-1+1=q by omega]

private def ar (i : Nat) := if i=0 then 1000 else 1
private def value (A : Nat → Nat) (i b c : Nat) := 2^b*41^c*A i-1
private def box (A : Nat → Nat) (b nb c nc : Nat) :=
  (band 0 16).flatMap fun i => (band b nb).flatMap fun j => (band c nc).map (value A i j)

private theorem flat (xs : List Nat) (g : Nat → List Nat) (f : Nat → Nat) :
    S (xs.flatMap g) f = S xs (fun i => S (g i) f) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simpa only [S,List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using congrArg (S (g i) f + ·) ih

private theorem box_bound {A f : Nat → Nat} {L : Nat} (b nb c nc : Nat)
    (hA : ∀ i, i<16 → 1000 ≤ A i*ar i)
    (cap : ∀ i, i<16 → ∀ j k, (2^j*41^k*A i)*f (value A i j k) ≤ 12*L) :
    (1000*(2^b*40*41^c))*S (box A b nb c nc) f ≤ (1015*984)*L := by
  let row := fun i j => S (band c nc) (fun k => f (value A i j k))
  let plane := fun i => S (band b nb) (row i)
  have rbound (i : Nat) (hi : i<16) (j : Nat) : 2^j*(40*41^c*A i*row i j) ≤ 41*(12*L) := by
    have h := geometric 41 (12*L) (by decide) (fun k => (2^j*A i)*f (value A i j k)) c nc (by
      intro k _
      calc
        _ = (2^j*41^k*A i)*f (value A i j k) := by ac_rfl
        _ ≤ _ := cap i hi j k)
    rw [pull] at h
    change 40*41^c*((2^j*A i)*row i j) ≤ _ at h
    exact (show 2^j*(40*41^c*A i*row i j) = 40*41^c*((2^j*A i)*row i j) by ac_rfl) ▸ h
  have pbound (i : Nat) (hi : i<16) : (2^b*40*41^c)*A i*plane i ≤ 984*L := by
    have h := geometric 2 (41*(12*L)) (by decide) (fun j => (40*41^c*A i)*row i j) b nb
      (fun j _ => rbound i hi j)
    rw [pull] at h
    change 1*2^b*((40*41^c*A i)*plane i) ≤ _ at h
    simpa only [Nat.one_mul, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h
  have point (i : Nat) (hi : i ∈ band 0 16) :
      (1000*(2^b*40*41^c))*plane i ≤ (984*L)*ar i := by
    have hr : i<16 := (band_mem.mp hi).2
    calc
      _ ≤ ((A i*ar i)*(2^b*40*41^c))*plane i :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hA i hr))
      _ = ((2^b*40*41^c)*A i*plane i)*ar i := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (pbound i hr)
  have ht := sum_le (band 0 16) point
  rw [pull,pull] at ht
  have identifier : S (box A b nb c nc) f = S (band 0 16) plane := by
    unfold box
    rw [flat]
    apply congrArg List.sum
    apply map_eq
    intro i _
    rw [flat]
    change S (band b nb) _ = S (band b nb) (row i)
    apply congrArg List.sum
    apply map_eq
    intro j _
    simp [row,S,List.map_map,Function.comp_def]
  rw [identifier]
  have arsum : S (band 0 16) ar = 1015 := by decide +kernel
  rw [arsum] at ht
  simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using ht

private theorem finite_bounds (xs : List Nat) (A : Nat → Nat)
    (rep : ∀ p ∈ xs, ∃ i b c, i<16 ∧ 1≤b ∧ (33≤b ∨ 6≤c) ∧ p+1=2^b*41^c*A i) :
    ∃ B C : Nat, ∀ p ∈ xs, ∃ i b c, i<16 ∧ 1≤b ∧ b<B ∧ c<C ∧
      (33≤b ∨ 6≤c) ∧ p+1=2^b*41^c*A i := by
  induction xs with
  | nil => exact ⟨0,0,by simp⟩
  | cons p ps ih =>
    obtain ⟨i,b,c,hi,hb,t,hp⟩ := rep p (by simp)
    obtain ⟨B,C,hh⟩ := ih (fun x hx => rep x (by simp [hx]))
    refine ⟨B+b+1,C+c+1,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with eq|mem
    · subst x; exact ⟨i,b,c,hi,hb,by omega,by omega,t,hp⟩
    · obtain ⟨j,v,w,jb,vb,vt,wt,tt,xp⟩ := hh x mem
      exact ⟨j,v,w,jb,vb,by omega,by omega,tt,xp⟩

/-- Bound the complete tail over arbitrary finite sets of distinct base
primes by embedding them in two finite geometric rectangles. -/
theorem tail_bound (xs : List Nat) (L : Nat) (budget A : Nat → Nat) (nd : xs.Nodup)
    (anchors : ∀ i, i<16 → 1000 ≤ A i*(if i=0 then 1000 else 1))
    (rep : ∀ p ∈ xs, ∃ i b c, i<16 ∧ 1≤b ∧ (33≤b ∨ 6≤c) ∧ p+1=2^b*41^c*A i)
    (cap : ∀ p ∈ xs, (p+1)*budget p ≤ 12*L) : 10^12*(xs.map budget).sum ≤ 5540*L := by
  let f := fun p => if p∈xs then budget p else 0
  have eq : (xs.map budget).sum = S xs f := by
    exact congrArg List.sum (map_eq xs (fun p hp => by simp [f,hp]))
  have bound (i : Nat) (_ : i<16) (b c : Nat) :
      (2^b*41^c*A i)*f (value A i b c) ≤ 12*L := by
    by_cases h : value A i b c ∈ xs
    · have le : 2^b*41^c*A i ≤ value A i b c+1 := by unfold value; omega
      simpa [f,h] using Nat.le_trans (Nat.mul_le_mul_right (budget (value A i b c)) le) (cap _ h)
    · simp [f,h]
  obtain ⟨B,C,r⟩ := finite_bounds xs A rep
  let left := box A 33 B 0 C
  let right := box A 1 B 6 C
  have embed : ∀ p ∈ xs, p ∈ left++right := by
    intro p hp
    obtain ⟨i,b,c,hi,hb,hB,hC,ht,he⟩ := r p hp
    have vi : value A i b c = p := by unfold value; omega
    have mem (u v : Nat) (hu : u≤b) (hv : v≤c) : p ∈ box A u B v C := by
      apply List.mem_flatMap.mpr
      refine ⟨i,band_mem.mpr ⟨by omega,by omega⟩,List.mem_flatMap.mpr ?_⟩
      exact ⟨b,band_mem.mpr ⟨hu,by omega⟩,List.mem_map.mpr ⟨c,band_mem.mpr ⟨hv,by omega⟩,vi⟩⟩
    rcases ht with h|h
    · exact List.mem_append_left _ (mem 33 0 h (by omega))
    · exact List.mem_append_right _ (mem 1 6 hb h)
  have incl := Force8191Forest.total_subset f nd embed
  change S xs f ≤ S (left++right) f at incl
  have add : S (left++right) f = S left f + S right f := by simp [S]
  rw [add] at incl
  have l := box_bound (A:=A) (f:=f) (L:=L) 33 B 0 C anchors bound
  have r' := box_bound (A:=A) (f:=f) (L:=L) 1 B 6 C anchors bound
  change (1000*(2^33*40*41^0))*S left f ≤ (1015*984)*L at l
  change (1000*(2^1*40*41^6))*S right f ≤ (1015*984)*L at r'
  rw [eq]
  omega

end Alternative41RefinedTail
