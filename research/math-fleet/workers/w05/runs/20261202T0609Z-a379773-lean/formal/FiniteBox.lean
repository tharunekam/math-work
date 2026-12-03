import Common

namespace A379773.FiniteBox

abbrev LE : List ℕ → List ℕ → Prop := List.Forall₂ (· ≤ ·)

theorem le_append {a b c d : List ℕ} (hab : LE a b) (hcd : LE c d) :
    LE (a ++ c) (b ++ d) := by
  induction hab with
  | nil => exact hcd
  | cons h _ ih => exact .cons h ih

theorem le_refl (a : List ℕ) : LE a a := by
  induction a with
  | nil => exact .nil
  | cons _ _ ih => exact .cons le_rfl ih

theorem le_valueFrom {a b : List ℕ} (hab : LE a b) (i : ℕ) :
    valueFrom i a ≤ valueFrom i b := by
  induction hab generalizing i with
  | nil => simp [valueFrom]
  | cons he _ ih =>
    apply Nat.mul_le_mul _ (ih (i+1))
    exact Nat.pow_le_pow_right (by rw [prime_eq_nth]; exact
      (Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i).pos) he

def H (a : List ℕ) := (a.map (fun x => x/2+1)).prod
def G (a : List ℕ) := a.prod - H a

theorem H_le_prod {a : List ℕ} (ha : ∀ x ∈ a, 2 ≤ x) : H a ≤ a.prod := by
  induction a with
  | nil => rfl
  | cons x t ih =>
    have h := ha x (by simp)
    exact Nat.mul_le_mul (by omega : x/2+1 ≤ x) (ih (fun y hy => ha y (by simp [hy])))

theorem le_H {a b : List ℕ} (hab : LE a b) : H a ≤ H b := by
  induction hab with
  | nil => rfl
  | @cons x y _ _ he _ ih => exact Nat.mul_le_mul (by omega : x/2+1 ≤ y/2+1) ih

theorem G_cons {x : ℕ} {t : List ℕ} (hx : 2 ≤ x) (ht : ∀ z ∈ t, 2 ≤ z) :
    G (x::t) = x * G t + (x - (x/2+1)) * H t := by
  have hp := H_le_prod ht
  have hs : x/2+1 ≤ x := by omega
  simp only [G, H, List.prod_cons, List.map_cons] at *
  rw [Nat.mul_sub, Nat.sub_mul]
  have h1 := Nat.mul_le_mul_left x hp
  have h2 := Nat.mul_le_mul_right ((t.map fun x => x / 2 + 1).prod) hs
  omega

theorem le_G {a b : List ℕ} (hab : LE a b) (ha : ∀ x ∈ a, 2 ≤ x) :
    G a ≤ G b := by
  have hb : ∀ x ∈ b, 2 ≤ x := by
    induction hab with
    | nil => simp
    | @cons x y a b h _ ih =>
      exact List.forall_mem_cons.mpr ⟨le_trans (ha x (by simp)) h,
        ih (fun z hz => ha z (by simp [hz]))⟩
  induction hab with
  | nil => rfl
  | @cons x y a b h ht ih =>
    obtain ⟨hx,ha⟩ := List.forall_mem_cons.mp ha
    obtain ⟨hy,hb⟩ := List.forall_mem_cons.mp hb
    rw [G_cons hx ha,G_cons hy hb]
    exact Nat.add_le_add (Nat.mul_le_mul h (ih ha hb))
      (Nat.mul_le_mul (by omega) (le_H ht))

theorem le_reverse {a b : List ℕ} (hab : LE a b) : LE a.reverse b.reverse := by
  induction hab with
  | nil => exact .nil
  | cons h _ ih => simpa only [List.reverse_cons] using le_append ih (.cons h .nil)

theorem le_replicate (l : List ℕ) (m : ℕ) (h : ∀ x ∈ l, m ≤ x) :
    LE (List.replicate l.length m) l := by
  induction l with
  | nil => exact .nil
  | cons x t ih =>
    obtain ⟨hx,ht⟩ := List.forall_mem_cons.mp h
    rw [List.length_cons,List.replicate_succ]
    exact .cons hx (ih ht)

theorem G_eq_score (a : List ℕ) : G a = score (a++[1]) := by
  simp [G,H,score,List.map_append,List.prod_append]

def cover (oracle : ℕ → ℕ → Bool) (caps : List ℕ) (suffix : List ℕ) (least : ℕ) : Bool :=
  let upper := caps.reverse ++ suffix
  let lower := List.replicate caps.length least ++ suffix
  if value (upper++[1]) ≤ 293388480000 then true
  else if oracle (value (lower++[1])) (G upper) then true
  else
    match caps with
    | [] => false
    | u::us => (List.range (u+1-least)).all fun k =>
        cover oracle us ((least+k)::suffix) (least+k)

theorem cover_sound {oracle : ℕ → ℕ → Bool}
    (horacle : ∀ x y, oracle x y = true →
      ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w)
    {caps rem suffix : List ℕ} {least : ℕ}
    (hc : LE rem caps) (hsort : rem.Pairwise (· ≤ ·))
    (hlo : ∀ e ∈ rem, least ≤ e)
    (h2 : ∀ e ∈ rem.reverse++suffix, 2 ≤ e)
    (hb : 293388480000 < value ((rem.reverse++suffix)++[1]))
    (hcheck : cover oracle caps suffix least = true) :
    Dominated (rem.reverse++suffix) := by
  induction hc generalizing suffix least with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at *
    change (if value (suffix++[1]) ≤ 293388480000 then true
      else if oracle (value (suffix++[1])) (G suffix) then true else false) = true at hcheck
    have hh : oracle (value (suffix++[1])) (G suffix) = true := by
      simpa [Nat.not_le.mpr hb] using hcheck
    obtain ⟨w,hw,hv,hs⟩ := horacle _ _ hh
    exact ⟨w,hw,hv,G_eq_score suffix ▸ hs⟩
  | @cons x u xs us hx hc ih =>
    have hhigh := le_append (le_reverse (List.Forall₂.cons hx hc)) (le_refl suffix)
    have hlow : LE (List.replicate (u::us).length least ++ suffix)
        ((x::xs).reverse++suffix) := by
      apply le_append _ (le_refl suffix)
      have hh := le_replicate (x::xs).reverse least (fun y hy => hlo y (List.mem_reverse.mp hy))
      simpa [hc.length_eq] using hh
    unfold cover at hcheck
    dsimp only at hcheck
    split_ifs at hcheck with hbound htest
    · have hle := le_valueFrom (le_append hhigh (le_refl [1])) 0
      unfold value at *
      omega
    · obtain ⟨w,hw,hv,hs⟩ := horacle _ _ htest
      refine ⟨w,hw,lt_of_lt_of_le hv (le_valueFrom (le_append hlow (le_refl [1])) 0),?_⟩
      rw [← G_eq_score]
      exact (le_G hhigh h2).trans hs
    · obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hsort
      have hlx := hlo x (by simp)
      have hv : x-least ∈ List.range (u+1-least) := List.mem_range.mpr (by omega)
      have hk := List.all_eq_true.mp hcheck (x-least) hv
      have heq : least+(x-least) = x := by omega
      rw [heq] at hk
      have hev : (x::xs).reverse++suffix = xs.reverse++(x::suffix) := by simp
      rw [hev] at h2 hb ⊢
      exact ih htail hfirst h2 hb hk

end A379773.FiniteBox
