import Common

namespace A379773

def ratio (f : ℕ → ℕ) (e : ℕ) : ℚ := (f e : ℚ) / e

def decay := ratio (·-1)
def halfRatio := ratio (fun e => e/2+1)

private theorem normalized_prod (f : ℕ → ℕ) (es : List ℕ) (hp : ∀e∈es,0<e) :
    ((es.map f).prod : ℚ) = (es.map (ratio f)).prod * es.prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have hh := hp e (by simp)
    simp only [List.map_cons,List.prod_cons,Nat.cast_mul]
    rw [ih (fun t ht => hp t (by simp [ht]))]
    dsimp [ratio]
    field_simp

private theorem nonneg_ratio_prod (f : ℕ → ℕ) (es : List ℕ) : 0 ≤ (es.map (ratio f)).prod := by
  apply List.prod_nonneg
  intro a ha
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
  unfold ratio
  positivity

private theorem decay_le_decay {a b : ℕ} (hab : a ≤ b) : decay a ≤ decay b := by
  by_cases ha : a=0
  · subst a
    simp [decay,ratio]
    positivity
  have hb : 0 < b := by omega
  have ha' : 0 < a := by omega
  simp only [decay,ratio]
  rw [div_le_div_iff₀ (by exact_mod_cast ha') (by exact_mod_cast hb)]
  rw [Nat.cast_sub (by omega : 1≤a),Nat.cast_sub (by omega : 1≤b)]
  push_cast
  have hab' : (a : ℚ) ≤ b := by exact_mod_cast hab
  linarith

private theorem decay_le_one (e : ℕ) : decay e ≤ 1 := by
  by_cases he : e=0
  · simp [he,decay,ratio]
  rw [decay,ratio,div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero he)]
  simp

private theorem halfRatio_le_one (e : ℕ) (he : 2≤e) : halfRatio e ≤ 1 := by
  rw [halfRatio,ratio,div_le_iff₀ (by exact_mod_cast (show 0<e by omega))]
  simp only [one_mul]
  exact_mod_cast (show e/2+1 ≤ e by omega)

private theorem halfRatio_le (e : ℕ) (he : 3≤e) : halfRatio e ≤ 3/4 := by
  rw [halfRatio,ratio,div_le_div_iff₀ (by exact_mod_cast (show 0<e by omega)) (by norm_num)]
  exact_mod_cast (show (e/2+1)*4 ≤ 3*e by omega)

private theorem prod_decay_mono {xs ys : List ℕ} (h : List.Forall₂ (·≤·) xs ys) :
    (xs.map decay).prod ≤ (ys.map decay).prod := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.map_cons,List.prod_cons]
    apply mul_le_mul (decay_le_decay hab) ih (nonneg_ratio_prod _ _) (by unfold decay ratio; positivity)

private theorem map_pow_bound (f : ℕ → ℚ) (b : ℚ) (xs : List ℕ)
    (hn : ∀e∈xs,0≤f e) (hm : ∀e∈xs,f e≤b) : (xs.map f).prod ≤ b^xs.length := by
  have hh := List.prod_map_le_prod_map₀ f (fun _ => b) hn hm
  simpa [List.map_const,List.prod_replicate] using hh

theorem ratio_dominance (pre tail caps : List ℕ) (e u : ℕ)
    (hs : Shape ((pre++tail)++[e])) (hc : List.Forall₂ (·≤·) tail caps) (he : e≤u)
    (hfixed : (u:ℚ) * (caps.map decay).prod + (3/4 : ℚ)^tail.length ≤ 1) :
    e*((pre++tail).map (·-1)).prod + (e%2)*((pre++tail).map fun a=>a/2+1).prod ≤ (pre++tail).prod := by
  let xs := pre++tail
  have hxs : ∀t∈xs,2≤t := fun t ht => hs.2.1 t (List.mem_append_left _ ht)
  have hpos : ∀t∈xs,0<t := fun t ht => (by omega : 0<2).trans_le (hxs t ht)
  have he2 : 2≤e := hs.2.1 e (by simp)
  have hpre : (pre.map decay).prod ≤ 1 := by
    apply le_trans (map_pow_bound decay 1 pre
      (fun _ _ => by unfold decay ratio; positivity) (fun e _ => decay_le_one e))
    simp
  have hB : (xs.map decay).prod ≤ (caps.map decay).prod := by
    dsimp [xs]
    rw [List.map_append,List.prod_append]
    exact (mul_le_of_le_one_left (nonneg_ratio_prod _ _) hpre).trans (prod_decay_mono hc)
  have hC : (e%2:ℕ) * (xs.map halfRatio).prod ≤ (3/4:ℚ)^tail.length := by
    by_cases heven : e%2=0
    · rw [heven]
      simp only [Nat.cast_zero,zero_mul]
      positivity
    have hodd : e%2=1 := by omega
    have he3 : 3 ≤ e := by omega
    have hlarge : ∀t∈tail,3≤t := fun t ht => he3.trans
      ((List.pairwise_append.mp hs.1).2.2 t (List.mem_append_right _ ht) e (by simp))
    have hpreC : (pre.map halfRatio).prod ≤ 1 := by
      apply le_trans (map_pow_bound halfRatio 1 pre
        (fun _ _ => by unfold halfRatio ratio; positivity)
        (fun t ht => halfRatio_le_one _ (hxs t (List.mem_append_left _ ht))))
      simp
    rw [hodd]
    simp only [Nat.cast_one,one_mul,xs,List.map_append,List.prod_append]
    exact (mul_le_of_le_one_left (nonneg_ratio_prod _ _) hpreC).trans
      (map_pow_bound halfRatio (3/4) tail (fun _ _ => by unfold halfRatio ratio; positivity)
        (fun t ht => halfRatio_le _ (hlarge t ht)))
  have hd := mul_le_mul (show (e:ℚ)≤u by exact_mod_cast he) hB (nonneg_ratio_prod _ xs) (by positivity)
  have hsum := (add_le_add hd hC).trans hfixed
  have hmul := mul_le_mul_of_nonneg_right hsum (show 0≤(xs.prod:ℚ) by positivity)
  have hA := normalized_prod (·-1) xs hpos
  have hD := normalized_prod (fun a=>a/2+1) xs hpos
  change (↑((xs.map (fun a : ℕ => (a-1:ℕ))).prod):ℚ) = (xs.map decay).prod * xs.prod at hA
  change (↑((xs.map fun a : ℕ => (a/2+1:ℕ)).prod):ℚ) = (xs.map halfRatio).prod * xs.prod at hD
  change e*(xs.map (·-1)).prod + (e%2)*(xs.map fun a=>a/2+1).prod ≤ xs.prod
  exact_mod_cast (show (e:ℚ)*(↑((xs.map (fun a : ℕ => (a-1:ℕ))).prod):ℚ) + (e%2:ℕ)*(↑((xs.map fun a : ℕ => (a/2+1:ℕ)).prod):ℚ) ≤ (xs.prod:ℚ) by
    rw [hA,hD]
    linarith)
end A379773
