import Init

namespace A087597.SharpFamily

private theorem five_cancel {a b : Nat} (ha : ¬5 ∣ a) (h : 5 ∣ a*b) : 5 ∣ b := by
  have hab := Nat.mod_eq_zero_of_dvd h
  rw [Nat.mul_mod] at hab
  have htable : ∀ (i j : Fin 5), (i.val*j.val)%5=0 → i.val=0 ∨ j.val=0 := by decide
  have h' := htable ⟨a%5,Nat.mod_lt a (by decide)⟩ ⟨b%5,Nat.mod_lt b (by decide)⟩ hab
  exact Nat.dvd_of_mod_eq_zero (h'.resolve_left (fun hz => ha (Nat.dvd_of_mod_eq_zero hz)))

private theorem five_pow_cancel (k a b : Nat) (ha : ¬5 ∣ a) (h : 5^k ∣ a*b) :
    5^k ∣ b := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,hu⟩ := h
    rw [Nat.pow_succ] at hu
    have h5 : 5 ∣ a*b := ⟨5^k*u, by simpa only [Nat.mul_assoc, Nat.mul_left_comm,
      Nat.mul_comm] using hu⟩
    obtain ⟨v,hv⟩ := five_cancel ha h5
    subst b
    have hcancel : a*v=5^k*u := by
      apply Nat.mul_left_cancel (n:=5) (by decide)
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hu
    obtain ⟨s,hs⟩ := ih v ⟨u,hcancel⟩
    exact ⟨s, by rw [hs,Nat.pow_succ]; simp only [Nat.mul_left_comm,Nat.mul_comm]⟩

private theorem consecutive_split (k j : Nat) (h : 5^k ∣ j*(j+1)) :
    5^k ∣ j ∨ 5^k ∣ j+1 := by
  by_cases hj : 5 ∣ j
  · left
    have hsucc : ¬5 ∣ j+1 := by omega
    apply five_pow_cancel k (j+1) j hsucc
    simpa only [Nat.mul_comm] using h
  · exact Or.inr (five_pow_cancel k j (j+1) hj h)

private theorem separated (r : Nat) : 3*2^(r+2)+1 < 5^(r+2) := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [show r+1+2=(r+2)+1 by omega, Nat.pow_succ 2 (r+2), Nat.pow_succ 5 (r+2)]
    omega

private theorem double_triangular (j : Nat) : 2*(j*(j+1)/2)=j*(j+1) := by
  have h2 : (j*(j+1))%2=0 := by
    rw [Nat.mul_mod,Nat.add_mod]
    have hj : j%2=0 ∨ j%2=1 := by omega
    rcases hj with h | h <;> simp [h]
  omega

/-- Among the values 15·10^r, only the first is triangular. -/
theorem triangular_fifteen_pow_ten (r : Nat) :
    (∃ j : Nat, 15*10^r=j*(j+1)/2) ↔ r=0 := by
  constructor
  · rintro ⟨j,h⟩
    cases r with
    | zero => rfl
    | succ s =>
      exfalso
      have heq : j*(j+1) = (3*2^(s+2))*5^(s+2) := by
        rw [← double_triangular j, ← h, Nat.mul_assoc 3, ← Nat.mul_pow 2 5]
        change 2*(15*10^(s+1))=3*10^(s+2)
        rw [show s+2=(s+1)+1 by omega,Nat.pow_succ 10 (s+1)]
        omega
      have hd : 5^(s+2) ∣ j*(j+1) := ⟨3*2^(s+2), by simpa only [Nat.mul_comm] using heq⟩
      have hj : 0<j := by
        cases j with
        | zero =>
          have hp := Nat.pow_pos (n:=s+1) (by decide : 0<10)
          simp at h
          omega
        | succ n => omega
      have hlarge : 5^(s+2) ≤ j+1 := by
        rcases consecutive_split (s+2) j hd with h1 | h2
        · exact Nat.le_succ_of_le (Nat.le_of_dvd hj h1)
        · exact Nat.le_of_dvd (by omega) h2
      have hsep := separated s
      have hfirst : 3*2^(s+2)<j := by omega
      have hlt := Nat.mul_lt_mul_of_pos_right hfirst (Nat.pow_pos (n:=s+2) (by decide : 0<5))
      have hle := Nat.mul_le_mul (Nat.le_refl j) hlarge
      omega
  · rintro rfl
    exact ⟨5,by decide⟩

#print axioms triangular_fifteen_pow_ten

private def repunit : Nat → Nat
  | 0 => 0
  | k+1 => 1+10*repunit k

private theorem repunit_id (k : Nat) : 9*repunit k+1=10^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [repunit,Nat.pow_succ]
    omega

private def value : List Nat → Nat
  | [] => 0
  | a::t => a+10*value t

private theorem append_value (a b : List Nat) :
    value (a++b)=value a+10^a.length*value b := by
  induction a with
  | nil => simp [value]
  | cons x t ih =>
    simp only [List.cons_append, value, List.length_cons, Nat.pow_succ, ih, Nat.mul_add]
    rw [Nat.mul_right_comm (10^t.length) 10 (value b)]
    omega

private theorem repeated_value (a k : Nat) :
    value (List.replicate k a)=a*repunit k := by
  induction k with
  | zero => simp [value,repunit]
  | succ k ih =>
    simp only [List.replicate_succ,value,repunit,ih,Nat.mul_add,Nat.mul_one]
    rw [Nat.mul_left_comm]

private def word (k : Nat) :=
  List.replicate k 1 ++ (6::List.replicate k 5)

private theorem word_value (k : Nat) :
    2*value (word k) = ((10^(k+1)-1)/3)*((10^(k+1)-1)/3+1) := by
  let R:=repunit k
  have hp : 10^k=9*R+1 := (repunit_id k).symm
  have hi : (10^(k+1)-1)/3=3+30*R := by
    rw [Nat.pow_succ 10 k,hp]
    omega
  rw [hi]
  simp only [word,append_value,List.length_replicate,repeated_value,value,Nat.one_mul,hp]
  change 2*(R+(9*R+1)*(6+10*(5*R)))=(3+30*R)*(3+30*R+1)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
  simp only [Nat.mul_left_comm,Nat.mul_comm]
  omega

private def gap (a b : Nat) : Nat := ((a:Int)-(b:Int)).natAbs
private def edgeSum : Nat → List Nat → Nat
  | _,[] => 0
  | a,b::t => gap a b + 10*edgeSum b t

private theorem edges_rep (a k : Nat) (t : List Nat) :
    edgeSum a (List.replicate k a ++ t) = 10^k*edgeSum a t := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.cons_append,edgeSum,ih,Nat.pow_succ]
    simp only [gap,Int.sub_self,Int.natAbs_zero,Nat.zero_add]
    simp only [Nat.mul_assoc,Nat.mul_comm]

private theorem word_edges (k : Nat) :
    edgeSum 1 (List.replicate k 1 ++ (6::List.replicate (k+1) 5))=15*10^k := by
  rw [edges_rep, List.replicate_succ]
  simp only [edgeSum,show gap 1 6=5 by decide,show gap 6 5=1 by decide]
  have hzero : edgeSum 5 (List.replicate k 5)=0 := by
    have h:=edges_rep 5 k []
    simpa only [List.append_nil,edgeSum,Nat.mul_zero] using h
  rw [hzero]
  omega

/-- Decimal adjacent differences, taking the units digit first and omitting a leading-zero edge. -/
def decimalDifference (n : Nat) : Nat :=
  if n<10 then 0
  else gap (n%10) ((n/10)%10) + 10*decimalDifference (n/10)
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

private theorem decimal_word (a : Nat) (t : List Nat) (ha : a<10)
    (ht : ∀ x ∈ t, 0<x ∧ x<10) :
    decimalDifference (value (a::t))=edgeSum a t := by
  induction t generalizing a with
  | nil =>
    simp only [value,Nat.mul_zero,Nat.add_zero,edgeSum]
    rw [decimalDifference];simp [ha]
  | cons b t ih =>
    have hb:=ht b (by simp)
    have hd : ∀ x ∈ t, 0<x ∧ x<10 := fun x hx => ht x (by simp [hx])
    have hv : 0<value (b::t) := by simp only [value]; omega
    have hvmod : value (b::t)%10=b := by simp only [value]; omega
    have hlarge : ¬value (a::b::t)<10 := by change ¬a+10*value (b::t)<10; omega
    have hlow : value (a::b::t)%10=a := by change (a+10*value (b::t))%10=a; omega
    have hhigh : value (a::b::t)/10=value (b::t) := by change (a+10*value (b::t))/10=value (b::t); omega
    rw [decimalDifference,if_neg hlarge,hlow,hhigh,hvmod,ih b hb.2 hd,edgeSum]

/-- The output for every input index (10^(k+2)-1)/3. -/
theorem sharp_word_output (k : Nat) :
    let n:=(10^(k+2)-1)/3
    decimalDifference (n*(n+1)/2)=15*10^k := by
  dsimp only
  have hw:=word_value (k+1)
  have hp : ((10^(k+2)-1)/3)*(((10^(k+2)-1)/3)+1)/2 = value (word (k+1)) := by
    rw [← hw]
    omega
  rw [hp]
  change decimalDifference (value (List.replicate (k+1) 1 ++ (6::List.replicate (k+1) 5)))=_
  rw [List.replicate_succ (n:=k) (a:=1),List.cons_append,decimal_word]
  · exact word_edges k
  · decide
  · intro x hx
    simp only [List.mem_append,List.mem_cons,List.mem_replicate] at hx
    rcases hx with ⟨_,rfl⟩ | rfl | ⟨_,rfl⟩ <;> decide

/-- Exactly the exponents 1 and 2 work along the normalized repdigit family. -/
theorem classify_sharp_family (k : Nat) (hk : 0<k) :
    (let n:=(10^k-1)/3; ∃ j, decimalDifference (n*(n+1)/2)=j*(j+1)/2) ↔ k=1 ∨ k=2 := by
  cases k with
  | zero => omega
  | succ k =>
    cases k with
    | zero => exact iff_of_true ⟨0,by change decimalDifference 6=0; simp [decimalDifference]⟩ (Or.inl rfl)
    | succ k =>
      simp only
      rw [sharp_word_output k,triangular_fifteen_pow_ten]
      omega

#print axioms sharp_word_output
#print axioms classify_sharp_family

end A087597.SharpFamily
