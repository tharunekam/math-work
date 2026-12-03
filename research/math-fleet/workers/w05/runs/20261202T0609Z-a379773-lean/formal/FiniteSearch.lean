import FiniteBox
import Dominance
import RatioBounds

namespace A379773.FiniteBox

def shrink (a : List ℕ) := (a.map (·-1)).prod

def ratioPass (xs : List ℕ) (h : ℕ) : Bool :=
  decide (0 < xs.length ∧
    h * shrink xs * 4^xs.length + 3^xs.length * xs.prod ≤ xs.prod * 4^xs.length)

theorem prod_decay (xs : List ℕ) (hp : ∀ x ∈ xs, 0 < x) :
    (xs.map decay).prod = (shrink xs : ℚ) / xs.prod := by
  induction xs with
  | nil => simp [shrink]
  | cons x t ih =>
    have hh := hp x (by simp)
    have ht : ∀ y ∈ t, 0 < y := fun y hy => hp y (by simp [hy])
    simp only [List.map_cons,List.prod_cons]
    rw [ih ht]
    simp [shrink,decay,ratio,div_mul_div_comm]

theorem ratioPass_sound {es upper : List ℕ} (h : ℕ) (hShape : Shape (es++[h]))
    (hcap : LE es upper) (hpass : ratioPass upper h = true) : Dominated (es++[h]) := by
  obtain ⟨hne,hm⟩ : 0 < upper.length ∧ _ := of_decide_eq_true hpass
  have hpos : ∀ x ∈ es, 0 < x :=
    fun x hx => Nat.zero_lt_of_lt (hShape.2.1 x (List.mem_append_left _ hx))
  have hp : ∀ x ∈ upper, 0 < x := by
    clear hShape hpass hm hne
    induction hcap with
    | nil => simp
    | @cons x y xs ys he hc ih =>
      exact List.forall_mem_cons.mpr ⟨(hpos x (by simp)).trans_le he,
        ih (fun z hz => hpos z (by simp [hz]))⟩
  have hprod : 0 < upper.prod := List.prod_pos hp
  have hcast : (h : ℚ) * shrink upper * 4^upper.length + 3^upper.length * upper.prod ≤
      upper.prod * 4^upper.length := by exact_mod_cast hm
  have hrat : (h : ℚ) * (upper.map decay).prod + (3/4:ℚ)^upper.length ≤ 1 := by
    rw [prod_decay upper hp, div_pow]
    have hp' : (0:ℚ) < upper.prod := by exact_mod_cast hprod
    have hfour : (0:ℚ) < 4^upper.length := by positivity
    field_simp
    nlinarith only [hcast]
  have hlength := hcap.length_eq
  apply dominated_last_increment es h hShape (by omega)
  exact ratio_dominance [] es upper h h (by simpa using hShape) hcap le_rfl (by simpa [hlength] using hrat)

def search (oracle : ℕ → ℕ → Bool) (h : ℕ) (caps : List ℕ)
    (suffix : List ℕ) (least : ℕ) : Bool :=
  let upper := caps.reverse ++ suffix
  let lower := List.replicate caps.length least ++ suffix
  if value ((upper++[h])++[1]) ≤ 293388480000 then true
  else if ratioPass upper h then true
  else if oracle (value ((lower++[h])++[1])) (G (upper++[h])) then true
  else
    match caps with
    | [] => false
    | u::us => (List.range (u+1-least)).all fun k =>
        search oracle h us ((least+k)::suffix) (least+k)

theorem search_sound {oracle : ℕ → ℕ → Bool}
    (horacle : ∀ x y, oracle x y = true →
      ∃ w, Admissible w ∧ value w < x ∧ y ≤ score w)
    {caps rem suffix : List ℕ} {least h : ℕ}
    (hc : LE rem caps) (hsort : rem.Pairwise (· ≤ ·)) (hlo : ∀ e ∈ rem, least ≤ e)
    (hshape : Shape ((rem.reverse++suffix)++[h]))
    (hb : 293388480000 < value (((rem.reverse++suffix)++[h])++[1]))
    (hcheck : search oracle h caps suffix least = true) :
    Dominated ((rem.reverse++suffix)++[h]) := by
  induction hc generalizing suffix least with
  | nil =>
    simp only [List.reverse_nil,List.nil_append] at *
    change (if value ((suffix++[h])++[1]) ≤ 293388480000 then true
      else if ratioPass suffix h then true
      else if oracle (value ((suffix++[h])++[1])) (G (suffix++[h])) then true else false) =
      true at hcheck
    rw [if_neg (Nat.not_le.mpr hb)] at hcheck
    split_ifs at hcheck with hr ho
    · exact ratioPass_sound h hshape (le_refl suffix) hr
    · obtain ⟨w,hw,hv,hs⟩ := horacle _ _ ho
      exact ⟨w,hw,hv,G_eq_score _ ▸ hs⟩
  | @cons x u xs us hx hc ih =>
    have hhigh := le_append (le_reverse (List.Forall₂.cons hx hc)) (le_refl suffix)
    have hlow : LE (List.replicate (u::us).length least ++ suffix)
        ((x::xs).reverse++suffix) := by
      apply le_append _ (le_refl suffix)
      have hh := le_replicate (x::xs).reverse least (fun y hy => hlo y (List.mem_reverse.mp hy))
      simpa [hc.length_eq] using hh
    unfold search at hcheck
    dsimp only at hcheck
    split_ifs at hcheck with hbound hr ho
    · have hle := le_valueFrom (le_append (le_append hhigh (le_refl [h])) (le_refl [1])) 0
      unfold value at *
      omega
    · exact ratioPass_sound h hshape hhigh hr
    · obtain ⟨w,hw,hv,hs⟩ := horacle _ _ ho
      refine ⟨w,hw,lt_of_lt_of_le hv
        (le_valueFrom (le_append (le_append hlow (le_refl [h])) (le_refl [1])) 0),?_⟩
      rw [← G_eq_score]
      exact (le_G (le_append hhigh (le_refl [h])) hshape.2.1).trans hs
    · obtain ⟨hfirst,htail⟩ := List.pairwise_cons.mp hsort
      have hlx := hlo x (by simp)
      have hv : x-least ∈ List.range (u+1-least) := List.mem_range.mpr (by omega)
      have hk := List.all_eq_true.mp hcheck (x-least) hv
      rw [show least+(x-least) = x by omega] at hk
      have hev : (x::xs).reverse++suffix = xs.reverse++(x::suffix) := by simp
      rw [hev] at hshape hb ⊢
      exact ih htail hfirst hshape hb hk

end A379773.FiniteBox
