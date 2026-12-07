import Init

/-! The ordinary ordered representation count for a product of quotient
indices and least residues. Counts are for lists, with multiplicity. -/
namespace Erdos66.ProductCarry

private theorem block_order {i j a b M : Nat} (ha : a < M) (hij : i < j) :
    i * M + a < j * M + b := by
  have h := Nat.mul_le_mul_right M (show i + 1 ≤ j by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

theorem digits_unique {i j d e M : Nat} (hd : d < M) (he : e < M)
    (h : i * M + d = j * M + e) : i = j ∧ d = e := by
  have hi : i = j := by
    if hlt : i < j then
      have h' := block_order (b := e) hd hlt
      omega
    else if hgt : j < i then
      have h' := block_order (b := d) he hgt
      omega
    else omega
  subst j
  exact ⟨rfl, by omega⟩

/-- Least residues create exactly two possibilities for an ordinary sum. -/
theorem encoded_sum_iff {M q r d e : Nat} (hr : r < M) (hd : d < M) (he : e < M)
    (i j : Nat) :
    (i * M + d) + (j * M + e) = q * M + r ↔
      (i + j = q ∧ d + e = r) ∨ (i + j + 1 = q ∧ d + e = M + r) := by
  have hsplit : (i * M + d) + (j * M + e) = (i + j) * M + (d + e) := by
    rw [Nat.add_mul]
    omega
  rw [hsplit]
  constructor
  · intro h
    by_cases hlow : d + e < M
    · exact Or.inl (digits_unique hlow hr h)
    · have hrem : d + e - M < M := by omega
      have hadd : (i + j + 1) * M + (d + e - M) = q * M + r := by
        rw [Nat.add_mul, Nat.one_mul]
        omega
      obtain ⟨hquot, hres⟩ := digits_unique hrem hr hadd
      exact Or.inr ⟨hquot, by omega⟩
  · rintro (⟨hi, hs⟩ | ⟨hi, hs⟩)
    · rw [hi, hs]
    · rw [← hi, hs, Nat.add_mul (i + j) 1, Nat.one_mul]
      omega

private def total {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + total f xs

private theorem total_congr {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x = g x) : total f xs = total g xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [total]
    rw [h y (by simp), ih (fun x hx => h x (by simp [hx]))]

private theorem total_add {α : Type} (xs : List α) (f g : α → Nat) :
    total (fun x => f x + g x) xs = total f xs + total g xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [total, ih]; omega

private theorem total_lmul {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    total (fun x => c * f x) xs = c * total f xs := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih => simp only [total, ih, Nat.mul_add]

private theorem total_rmul {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    total (fun x => f x * c) xs = total f xs * c := by
  induction xs with
  | nil => simp [total]
  | cons y ys ih => simp only [total, ih, Nat.add_mul]

private theorem total_zero {α : Type} (xs : List α) : total (fun _ => 0) xs = 0 := by
  induction xs <;> simp [total, *]

private theorem total_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total (fun x => total (f x) ys) xs = total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => simp [total, total_zero]
  | cons x tail ih => simp only [total, total_add, ih]

private theorem total_append {α : Type} (xs ys : List α) (f : α → Nat) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [List.cons_append, total, ih]; omega

private theorem total_map {α β : Type} (xs : List α) (f : β → Nat) (g : α → β) :
    total f (xs.map g) = total (fun x => f (g x)) xs := by
  induction xs <;> simp [total, *]

def productDigits (M : Nat) (B D : List Nat) : List Nat :=
  B.flatMap fun i => D.map fun d => i * M + d

private theorem total_product (M : Nat) (B D : List Nat) (f : Nat → Nat) :
    total f (productDigits M B D) = total (fun i => total (fun d => f (i * M + d)) D) B := by
  induction B with
  | nil => rfl
  | cons i tail ih =>
    simp only [productDigits, List.flatMap_cons, total_append, total_map, total]
    exact congrArg _ ih

private def hit (x y : Nat) : Nat := if x = y then 1 else 0

/-- Count all ordered pairs of entries with the specified sum. -/
def representations (A : List Nat) (n : Nat) : Nat :=
  total (fun a => total (fun b => hit (a + b) n) A) A

private theorem hit_split {M q r d e : Nat} (hr : r < M) (hd : d < M) (he : e < M)
    (i j : Nat) :
    hit ((i * M + d) + (j * M + e)) ((q + 1) * M + r) =
      hit (i+j) (q+1) * hit (d+e) r + hit (i+j) q * hit (d+e) (M+r) := by
  have h := encoded_sum_iff (q := q+1) hr hd he i j
  by_cases h₀ : i+j=q+1 <;> by_cases h₁ : i+j=q <;>
    by_cases h₂ : d+e=r <;> by_cases h₃ : d+e=M+r <;>
    simp_all [hit] <;> omega

/-- Ordinary count at a positive quotient. The same base list occurs twice
because the representations are ordered. -/
theorem representations_product_succ (M q r : Nat) (B D : List Nat)
    (hr : r < M) (hD : ∀ d ∈ D, d < M) :
    representations (productDigits M B D) ((q+1)*M+r) =
      representations B (q+1) * representations D r +
      representations B q * representations D (M+r) := by
  unfold representations
  simp only [total_product]
  apply Eq.trans (b := total (fun i => total (fun j => total (fun d => total (fun e =>
    hit ((i*M+d)+(j*M+e)) ((q+1)*M+r)) D) D) B) B)
  · apply total_congr
    intro i _
    exact total_swap D B (fun d j => total (fun e => hit ((i*M+d)+(j*M+e)) ((q+1)*M+r)) D)
  · apply Eq.trans (b := total (fun i => total (fun j => total (fun d => total (fun e =>
      hit (i+j) (q+1) * hit (d+e) r + hit (i+j) q * hit (d+e) (M+r)) D) D) B) B)
    · apply total_congr
      intro i _
      apply total_congr
      intro j _
      apply total_congr
      intro d hd
      apply total_congr
      intro e he
      exact hit_split hr (hD d hd) (hD e he) i j
    · simp only [total_add, total_lmul, total_rmul]

theorem representations_product {M q r : Nat} (B D : List Nat)
    (hr : r < M) (hq : 0 < q) (hD : ∀ d ∈ D, d < M) :
    representations (productDigits M B D) (q*M+r) =
      representations B q * representations D r +
      representations B (q-1) * representations D (M+r) := by
  cases q with
  | zero => omega
  | succ q => exact representations_product_succ M q r B D hr hD

private theorem total_const {α : Type} (xs : List α) (c : Nat) :
    total (fun _ => c) xs = xs.length * c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, List.length_cons, Nat.succ_mul]; omega

private def atMost (n t : Nat) : Nat := if n ≤ t then 1 else 0

private def before (n t : Nat) : Nat := if n < t then 1 else 0

def cumulative (A : List Nat) (t : Nat) : Nat :=
  total (fun a => total (fun b => atMost (a+b) t) A) A

def strictlyBelow (A : List Nat) (t : Nat) : Nat :=
  total (fun a => total (fun b => before (a+b) t) A) A

private theorem cumulative_split {M q r d e : Nat} (hr : r < M) (hd : d < M)
    (he : e < M) (i j : Nat) :
    atMost ((i*M+d)+(j*M+e)) ((q+1)*M+r) =
      before (i+j) q * 1 + hit (i+j) q * atMost (d+e) (M+r) +
      hit (i+j) (q+1) * atMost (d+e) r := by
  have hsplit : (i*M+d)+(j*M+e) = (i+j)*M+(d+e) := by rw [Nat.add_mul]; omega
  rw [hsplit]
  by_cases hlt : i+j < q
  · have h : (i+j+2)*M ≤ (q+1)*M :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.two_mul] at h
    have hin : (i+j)*M+(d+e) ≤ (q+1)*M+r := by omega
    have hn₀ : i+j ≠ q := by omega
    have hn₁ : i+j ≠ q+1 := by omega
    simp [atMost, before, hit, hlt, hin, hn₀, hn₁]
  by_cases hq : i+j=q
  · rw [hq, Nat.add_mul q 1, Nat.one_mul]
    have heq : (q*M+(d+e) ≤ q*M+M+r) ↔ d+e ≤ M+r := by omega
    simp [atMost, before, hit, heq]
  by_cases hsucc : i+j=q+1
  · rw [hsucc]
    have heq : ((q+1)*M+(d+e) ≤ (q+1)*M+r) ↔ d+e ≤ r := by omega
    simp [atMost, before, hit, heq]
  have h : (q+1+1)*M ≤ (i+j)*M := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul (q+1) 1, Nat.one_mul] at h
  have hout : ¬ ((i+j)*M+(d+e) ≤ (q+1)*M+r) := by omega
  simp [atMost, before, hit, hout, hlt, hq, hsucc]

/-- Count all ordered representations up to the target, including the
target. Quotient sums below q accept every pair of residues. The two
boundary quotient sums truncate the residue counts at M+r and at r. -/
theorem cumulative_product_succ (M q r : Nat) (B D : List Nat)
    (hr : r < M) (hD : ∀ d ∈ D, d < M) :
    cumulative (productDigits M B D) ((q+1)*M+r) =
      strictlyBelow B q * (D.length * D.length) +
      representations B q * cumulative D (M+r) +
      representations B (q+1) * cumulative D r := by
  unfold cumulative strictlyBelow representations
  simp only [total_product]
  apply Eq.trans (b := total (fun i => total (fun j => total (fun d => total (fun e =>
    atMost ((i*M+d)+(j*M+e)) ((q+1)*M+r)) D) D) B) B)
  · apply total_congr
    intro i _
    exact total_swap D B (fun d j => total (fun e =>
      atMost ((i*M+d)+(j*M+e)) ((q+1)*M+r)) D)
  · apply Eq.trans (b := total (fun i => total (fun j => total (fun d => total (fun e =>
      before (i+j) q * 1 + hit (i+j) q * atMost (d+e) (M+r) +
      hit (i+j) (q+1) * atMost (d+e) r) D) D) B) B)
    · apply total_congr
      intro i _
      apply total_congr
      intro j _
      apply total_congr
      intro d hd
      apply total_congr
      intro e he
      exact cumulative_split hr (hD d hd) (hD e he) i j
    · simp only [total_add, total_lmul, total_rmul, total_const, Nat.mul_one] <;> ac_rfl

end Erdos66.ProductCarry

#print axioms Erdos66.ProductCarry.encoded_sum_iff
#print axioms Erdos66.ProductCarry.representations_product

#print axioms Erdos66.ProductCarry.cumulative_product_succ
