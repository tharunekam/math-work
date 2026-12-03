import Common

namespace A379773

theorem valueFrom_append (i : ℕ) (xs ys : List ℕ) :
    valueFrom i (xs ++ ys) = valueFrom i xs * valueFrom (i+xs.length) ys := by
  induction xs generalizing i with
  | nil => simp [valueFrom]
  | cons x xs ih => simp only [List.cons_append, valueFrom, ih, List.length_cons, Nat.mul_assoc]
                    rw [show i+1+xs.length=i+(xs.length+1) by omega]

theorem valueFrom_pos (i : ℕ) (xs : List ℕ) : 0 < valueFrom i xs := by
  induction xs generalizing i with
  | nil => exact Nat.zero_lt_one
  | cons e xs ih => exact Nat.mul_pos (Nat.pow_pos (prime_prime i).pos) (ih _)

theorem score_append_one (es : List ℕ) :
    score (es++[1]) = es.prod - (es.map fun a => a/2+1).prod := by
  simp [score]

theorem prod_halfplus_le (es : List ℕ) (h : ∀e ∈ es, 2≤e) :
    (es.map fun a => a/2+1).prod ≤ es.prod := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have := h e (by simp)
    exact Nat.mul_le_mul (by omega : e/2+1 ≤ e) (ih (fun x hx => h x (by simp [hx])))

theorem cap_dominated_split (xs ys : List ℕ) (e l : ℕ)
    (hall : ∀ t ∈ xs ++ e::ys, 2 ≤ t)
    (hp : prime (xs.length+1+ys.length) * prime (xs.length+1+ys.length+1) < prime xs.length ^ l)
    (he : 2*l+2 ≤ e) : Dominated (xs ++ e::ys) := by
  let z := xs ++ (e-l)::ys
  have hl : 0 < l := by
    by_contra! hz
    have : l=0 := by omega
    simp [this] at hp
    have h1 := (prime_prime (xs.length+1+ys.length)).pos
    have h2 := (prime_prime (xs.length+1+ys.length+1)).pos
    omega
  have hz : 3 ≤ e-l := by omega
  refine ⟨(z++[2])++[1], ⟨?_,?_,?_⟩,?_,?_⟩
  · simp [z]; omega
  · intro t ht
    simp only [z,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with (((hh|hh|hh)|rfl)|rfl)
    · exact le_trans (by decide) (hall t (by simp [hh]))
    · omega
    · exact le_trans (by decide) (hall t (by simp [hh]))
    · decide
    · decide
  · exact ⟨e-l,by simp [z],hz⟩
  · let i := xs.length
    let r := xs.length+1+ys.length
    have hmul : prime i^(e-l)*(prime r*prime (r+1)) < prime i^e := by
      have hh := Nat.mul_lt_mul_of_pos_left hp (pow_pos (prime_prime i).pos (e-l))
      rw [←pow_add, Nat.sub_add_cancel (by omega : l ≤ e)] at hh
      exact hh
    have hpos := Nat.mul_pos (Nat.mul_pos (valueFrom_pos 0 xs) (valueFrom_pos (i+1) ys))
      (prime_prime r).pos
    have hh := Nat.mul_lt_mul_of_pos_left hmul hpos
    simp only [value, valueFrom_append,valueFrom,List.length_append,List.length_cons,
      List.length_nil,Nat.zero_add,pow_one,Nat.mul_one, z] 
    dsimp [i,r] at hh
    simpa only [pow_two,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,
      Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh
  · rw [score_append_one,score_append_one]
    let A := xs.prod * ys.prod
    let C := (xs.map fun a => a/2+1).prod * (ys.map fun a => a/2+1).prod
    have hca : C ≤ A := Nat.mul_le_mul (prod_halfplus_le xs (fun t ht => hall t (by simp [ht])))
      (prod_halfplus_le ys (fun t ht => hall t (by simp [ht])))
    have hf : 2*((e-l)/2+1) ≤ e/2+1+(e-2*l) := by omega
    have hd : e+(e-2*l) = 2*(e-l) := by omega
    have hnum : e*A + 2*((e-l)/2+1)*C ≤ 2*(e-l)*A + (e/2+1)*C := by
      have h1 := Nat.mul_le_mul_right C hf
      have h2 := Nat.mul_le_mul_left (e-2*l) hca
      rw [← hd]
      nlinarith
    have hh : e*A - (e/2+1)*C ≤ 2*(e-l)*A - 2*((e-l)/2+1)*C := by omega
    simpa [z,A,C,List.prod_append,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using hh

theorem capped_of_not_dominated (es : List ℕ) (hs : Shape es) (hn : ¬Dominated es) : Capped es := by
  intro i l h
  by_contra! hf
  let xs := es.take i.val
  let ys := es.drop (i.val+1)
  have hxs : xs.length = i.val := by simp [xs]
  have hsplit : xs ++ es[i]::ys = es := by
    dsimp [xs,ys]
    rw [List.getElem_cons_drop i.isLt,List.take_append_drop]
  have hlen : xs.length+1+ys.length = es.length := by
    have := congrArg List.length hsplit
    simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using this
  apply hn
  have hd := cap_dominated_split xs ys es[i] l (by rw [hsplit]; exact hs.2.1)
    (by rw [hlen,hxs]; exact h) (by omega)
  simpa only [hsplit] using hd

theorem dominated_last_increment (xs : List ℕ) (h : ℕ) (hshape : Shape (xs++[h]))
    (hlen : 1 ≤ xs.length)
    (hd : h*(xs.map (·-1)).prod + (h%2)*(xs.map fun a=>a/2+1).prod ≤ xs.prod) :
    Dominated (xs++[h]) := by
  have hh : 2 ≤ h := hshape.2.1 h (by simp)
  refine ⟨xs++[h+1],⟨by simpa using hlen,?_,h+1,by simp,by omega⟩,?_,?_⟩
  · intro t ht
    simp only [List.mem_append,List.mem_singleton] at ht
    rcases ht with ht|rfl
    · exact le_trans (by decide) (hshape.2.1 t (by simp [ht]))
    · omega
  · simp only [value,valueFrom_append,valueFrom,List.length_append,List.length_singleton,
      Nat.zero_add,pow_one,Nat.mul_one]
    rw [pow_succ,Nat.mul_assoc]
    gcongr
    · exact valueFrom_pos ..
    · exact (pow_pos (prime_prime _).pos _)
    · exact prime_strictMono (Nat.lt_succ_self _)
  · rw [score_append_one]
    simp only [score,List.prod_append,List.map_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,Nat.mul_one,Nat.add_sub_cancel]
    have hca := Nat.mul_le_mul (prod_halfplus_le xs (fun t ht => hshape.2.1 t (by simp [ht])))
      (by omega : h/2+1≤h)
    have he : (h+1)/2 = h/2 + h%2 := by omega
    rw [he]
    have h0 := Nat.mul_le_mul_left (h/2+h%2) (Nat.zero_le (xs.map (·/2)).prod)
    have h1 : xs.prod*h + (xs.map (·-1)).prod*h +
        (xs.map fun a=>a/2+1).prod*(h/2+h%2+1) ≤
      xs.prod*(h+1) + (xs.map (·/2)).prod*(h/2+h%2) + (xs.map fun a=>a/2+1).prod*(h/2+1) := by
      nlinarith
    omega

end A379773
