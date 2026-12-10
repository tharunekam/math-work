import ClassifierTwinsMatrix

namespace Cage70.Twins

theorem degree_sum (f : I → Bool) :
    degree f = ∑ i, if f i = true then (1 : ℕ) else 0 := by
  simp [degree]

theorem degree_perm (f : I → Bool) (p : Equiv.Perm I) :
    degree (fun i => f (p i)) = degree f := by
  rw [degree_sum, degree_sum]
  exact Equiv.sum_comp p (fun i => if f i = true then (1 : ℕ) else 0)

theorem Allowed.trans {b : Bool} {p q : Equiv.Perm I}
    (hp : Allowed b p) (hq : Allowed b q) : Allowed b (p.trans q) := by
  refine ⟨fun i j h => hq.1 _ _ (hp.1 i j h), fun e => ?_⟩
  simp only [Equiv.trans_apply, (hp.2 e).1, (hp.2 e).2, (hq.2 e).1, (hq.2 e).2,
    and_self]

theorem Allowed.weaken {b b' : Bool} {p : Equiv.Perm I}
    (hp : Allowed b p) (h : b' = true → b = true) : Allowed b' p :=
  ⟨hp.1, hp.2 ∘ h⟩

def changeLabels (M : Mat) (p q : Equiv.Perm I) : Mat := fun i j => M (p i) (q j)

theorem Laws.relabel {n : ℕ} {M : Mat} (h : Laws n M) {p q : Equiv.Perm I}
    (hp : Allowed (n != 12) p) (hq : Allowed (n != 12) q) :
    Laws n (changeLabels M p q) := by
  unfold changeLabels
  refine ⟨h.kind, fun i => ?_, fun j => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degree_perm]
    exact h.row _
  · rw [degree_perm (fun k => M k (q j))]
    exact h.col _
  · exact fun i j k ne he => h.rs _ _ _ (q.injective.ne ne) (hq.1 _ _ he)
  · exact fun i k j ne he => h.cs _ _ _ (p.injective.ne ne) (hp.1 _ _ he)
  · intro ne i
    rw [degree_perm, h.full ne]
    by_cases e : n = 11
    · have hzero := (hp.2 (by simp [e])).1
      have he : p i = 0 ↔ i = 0 := by
        exact ⟨fun e' => p.injective (e'.trans hzero.symm), fun e' => by rw [e', hzero]⟩
      simp only [he]
    · simp [e]
  · intro e
    rw [(hq.2 (by simp [e])).1, degree_perm (fun k => M k 0)]
    exact h.deficit e
  · intro e
    obtain ⟨a,b,c,d⟩ := h.path e
    obtain ⟨p0,p1⟩ := hp.2 (by simp [e])
    obtain ⟨q0,q1⟩ := hq.2 (by simp [e])
    refine ⟨fun j => by rw [p0, a], fun i => by rw [q0, b], by rw [p1,q1,c], ?_⟩
    simp only [degree_perm]
    rw [Equiv.sum_comp p (fun i => degree (M i))]
    exact d

namespace Orbit

/- Each of the 48 permutations uses six 3-bit positions. The first eight fix 0 and 1. -/
def permAt (v : ℕ) (k : Fin 48) (i : I) : I :=
  Fin.ofNat 6 ((v >>> (18 * k.val + 3 * i.val)) % 8)

def fwd : Fin 48 → I → I := permAt
  0x539484e505a9486a54c195a0654c895a225053b084ec05ab086ac4c1b1a06c4c8b1a22c0654c895306c4c8b139414ec0539484ec21306568895a06c688b1a9416ac05a9486ac21a4e505a9414ec05ab0195306c4c195a06c6814e521a9484ec21ab0895322c4c895a22c688

def rev : Fin 48 → I → I := permAt
  0x539414ec05a9416ac0654c1b13065681b1a2139484ec21a9486ac2254c8b13225688b1a4c195306c68195a06c9414ec0539416ac05a4c895322c68895a22c9484ec2139486ac21a4e5053b016a505ab0195306c4c195a06c6814e5213b086a521ab0895322c4c895a22c688

set_option maxHeartbeats 0 in
theorem inverses : ∀ k : Fin 48, ∀ i : I, rev k (fwd k i) = i ∧ fwd k (rev k i) = i := by
  decide +kernel

def perm (k : Fin 48) : Equiv.Perm I where
  toFun := fwd k
  invFun := rev k
  left_inv i := (inverses k i).1
  right_inv i := (inverses k i).2

set_option maxHeartbeats 0 in
private theorem patterns : ∀ k : Fin 48,
    (∀ i j : I, i.val / 2 = j.val / 2 → (fwd k i).val / 2 = (fwd k j).val / 2) ∧
    (k.val < 8 → fwd k 0 = 0 ∧ fwd k 1 = 1) := by
  decide +kernel

theorem permitted {k : Fin 48} {b : Bool} (hk : b = true → k.val < 8) :
    Allowed b (perm k) := ⟨(patterns k).1, (patterns k).2 ∘ hk⟩

def enc (f : I → Bool) : ℕ :=
  (f 0).toNat + 2 * (f 1).toNat + 4 * (f 2).toNat +
    8 * (f 3).toNat + 16 * (f 4).toNat + 32 * (f 5).toNat

def weight (w : ℕ) : ℕ :=
  if w = 0 then 0 else if w &&& (w - 1) = 0 then 1 else 2

def singles : List ℕ := [1,2,4,8,16,32]
def doubles : List ℕ := [5,6,9,10,17,18,20,24,33,34,36,40]
def lower : List ℕ := [0,2,4,6,8,10,16,18,20,24,32,34,36,40]
def nextRow : List ℕ := [0,4,8,16,20,24,32,36,40]

set_option maxHeartbeats 0 in
private theorem valid_rows : ∀ a b c d e f : Bool,
    let r : I → Bool := ![a,b,c,d,e,f]
    (∀ j : I, (enc r).testBit j.val = r j) ∧
    (degree r ≤ 2 →
     (∀ j k : I, j ≠ k → j.val / 2 = k.val / 2 → r j = true → r k = false) →
     weight (enc r) = degree r ∧
     (degree r = 1 → enc r ∈ singles) ∧
     (degree r = 2 → enc r ∈ doubles) ∧
     (r 0 = false → enc r ∈ lower) ∧
     (r 0 = false → r 1 = false → enc r ∈ nextRow)) := by
  decide +kernel

private theorem vec (f : I → Bool) :
    (![f 0, f 1, f 2, f 3, f 4, f 5] : I → Bool) = f := by
  funext i
  fin_cases i <;> rfl

theorem decode (f : I → Bool) (j : I) : (enc f).testBit j.val = f j := by
  have h := (valid_rows (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)).1
  rw [vec] at h
  exact h j

theorem weights {M : Mat} {n : ℕ} (h : Laws n M) (i : I) :
    weight (enc (M i)) = degree (M i) ∧
    (degree (M i) = 1 → enc (M i) ∈ singles) ∧
    (degree (M i) = 2 → enc (M i) ∈ doubles) ∧
    (M i 0 = false → enc (M i) ∈ lower) ∧
    (M i 0 = false → M i 1 = false → enc (M i) ∈ nextRow) := by
  have a := (valid_rows (M i 0) (M i 1) (M i 2) (M i 3) (M i 4) (M i 5)).2
  rw [vec] at a
  exact a (h.row i) (h.rs i)

def rank (x y : ℕ) := 64 * x + y

def Ordered (M : Mat) : Prop :=
  enc (M 2) ≤ enc (M 3) ∧ enc (M 4) ≤ enc (M 5) ∧
    rank (enc (M 2)) (enc (M 3)) ≤ rank (enc (M 4)) (enc (M 5))

theorem orderRows (M : Mat) :
    ∃ p : Equiv.Perm I, Allowed true p ∧ Ordered (fun i => M (p i)) := by
  classical
  let S := Finset.univ.filter (Allowed true)
  let key (p : Equiv.Perm I) :=
    4096 * rank (enc (M (p 2))) (enc (M (p 3))) + rank (enc (M (p 4))) (enc (M (p 5)))
  have mem : ∀ p, Allowed true p → p ∈ S :=
    fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
  have ne : S.Nonempty := ⟨Equiv.refl I, mem _ ⟨fun _ _ h => h, fun _ => ⟨rfl,rfl⟩⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_min_image S key ne
  have ha := (Finset.mem_filter.mp hp).2
  have h₁ := hm _ (mem _ ((permitted (k := 2) (fun _ => by decide)).trans ha))
  have h₂ := hm _ (mem _ ((permitted (k := 1) (fun _ => by decide)).trans ha))
  have h₃ := hm _ (mem _ ((permitted (k := 4) (fun _ => by decide)).trans ha))
  let a := enc (M (p 2))
  let b := enc (M (p 3))
  let c := enc (M (p 4))
  let d := enc (M (p 5))
  change 4096 * rank a b + rank c d ≤ 4096 * rank b a + rank c d at h₁
  change 4096 * rank a b + rank c d ≤ 4096 * rank a b + rank d c at h₂
  change 4096 * rank a b + rank c d ≤ 4096 * rank c d + rank a b at h₃
  refine ⟨p,ha,?_⟩
  change a ≤ b ∧ c ≤ d ∧ rank a b ≤ rank c d
  unfold rank at *
  omega

end Orbit
end Cage70.Twins

#print axioms Cage70.Twins.Laws.relabel
#print axioms Cage70.Twins.Orbit.permitted
#print axioms Cage70.Twins.Orbit.weights
#print axioms Cage70.Twins.Orbit.orderRows
