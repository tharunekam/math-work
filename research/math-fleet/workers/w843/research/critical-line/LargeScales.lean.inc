
/-- At the frequency transition, the second-derivative estimate gives a constant after square-root normalization. -/
lemma w843_transition {c : ℝ} {P m : ℕ} (A : 0 < c) (O : 1 ≤ P)
    (H : P+1 ≤ m) (hm : m < 2*P) (low : c ≤ P) (upper : (P:ℝ) ≤ 2*c) :
    ‖∑ n∈Icc P m, æ (Ý c n)‖^2 ≤ 4096*(P:ℝ) := by
 have U : (1 : ℝ) ≤ P := by exact_mod_cast O
 have wa : (0 : ℝ) < P := by linarith
 set q:ℝ:=c/(4*(P:ℝ)^2) with Q
 have B:0<q:=by positivity
 have J:∀ n,P ≤ n → n+2 ≤ m → q ≤ Ă (λ k ↦ -Ý c k) (n+1)-
   Ă (λ k ↦ -Ý c k) n:=by
  intro n hn V
  refine ī ?_ (ap2 A.le (show 1 ≤ n by omega))
  have T:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  rw[Q,ħ (by positivity) (by positivity)]
  have:=Ĉ (by positivity) T 2
  nlinarith
 have L:=afg (λ k ↦ -Ý c k) H B J
 have hD:Ă (λ k ↦ -Ý c k) (m-1)-Ă (λ k ↦ -Ý c k) P ≤ c/P:=by
  have a1:=(ᾗ A.le (show 1 ≤ m-1 by omega)).1
  have a2:=(ᾗ A.le O).2
  have Z:Ă (λ k ↦ -Ý c k) (m-1)=-Ă (Ý c) (m-1):=by simp only[Ă]; ring
  have e2:Ă (λ k ↦ -Ý c k) P=-Ă (Ý c) P:=by simp only[Ă]; ring
  rw[Z,e2]
  have:0 ≤ c/(((m-1:ℕ):ℝ)+1):=by positivity
  linarith
 have K:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ (c/P+2)*(6+4/å q):=by
  have e:∑ n∈Icc P m,æ (Ý c n)=(Ø ℂ) (∑ n∈Icc P m,æ (-Ý c n)):=by
   rw[Ἔ]
   exact û rfl (λ n _ ↦ by rw[Θ,Complex.conj_conj])
  rw[e,Ἂ]
  refine L.trans ?_
  have:0 ≤ 6+4/å q:=by positivity
  exact ą (by linarith) this
 have R:(c/P+2)^2 ≤ 2*(c/P)^2+8:=by nlinarith[ĩ (c/P-2)]
 have zr:(4/å q)^2=16/q:=by
  rw[ἀ,ᾲ B.le]; norm_num
 have hY:(6+4/å q)^2 ≤ 72+2*(16/q):=by
  nlinarith[ĩ (6-4/å q)]
 have N:16/q=64*(P:ℝ)^2/c:=by rw[Q]; field_simp; ring
 have G:‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ 
   (2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c)):=by
  have W:0 ≤ ‖∑ n∈Icc P m,æ (Ý c n)‖:=ċ _
  calc ‖∑ n∈Icc P m,æ (Ý c n)‖^2 ≤ ((c/P+2)*(6+4/å q))^2:=
        Ĉ W K 2
   _=(c/P+2)^2*(6+4/å q)^2:=by ring
   _ ≤ (2*(c/P)^2+8)*(72+2*(16/q)):=
       Ď R hY (by positivity) (by positivity)
   _=_:=by rw[N]
 have e:(2*(c/P)^2+8)*(72+2*(64*(P:ℝ)^2/c))=
   144*(c/P)^2+256*c+576+1024*((P:ℝ)^2/c):=by
  field_simp; ring
 rw[e] at G
 have ratio : c/P ≤ 1 := (div_le_one wa).2 low
 have ratio₀ : 0 ≤ c/P := by positivity
 have ratio₂ : (c/P)^2 ≤ 1 := by
  nlinarith [mul_nonneg ratio₀ (sub_nonneg.mpr ratio)]
 have quad : (P:ℝ)^2/c ≤ 2*P := by
  apply (div_le_iff₀ A).2
  nlinarith [mul_nonneg wa.le (sub_nonneg.mpr upper)]
 nlinarith

/-- Above twice the frequency, the first-derivative estimate handles all remaining scales. -/
lemma w843_low_frequency {c : ℝ} {P m : ℕ} (C : 0 < c) (Z : 1 ≤ P)
    (E : P ≤ m) (hm : m < 2*P) (low : 2*c ≤ P) (upper : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n∈Icc P m, æ (Ý c n)‖^2 ≤ 4096*(P:ℝ) := by
 have R : (1 : ℝ) ≤ P := by exact_mod_cast Z
 have M : (0 : ℝ) < P := by linarith
 set δ : ℝ := c/(2*P) with B
 have J : 0 < δ := by positivity
 have X : δ ≤ 1/2 := by
  dsimp only [δ]
  apply (div_le_iff₀ (by positivity)).2
  linarith
 have D : (3/2)*c ≤ P := by linarith
 have hd:∀ n,P ≤ n → n< m → ((0:ℤ):ℝ)+δ ≤ Ý c (n+1)-Ý c n∧
   Ý c (n+1)-Ý c n ≤ ((0:ℤ):ℝ)+1-δ:=by
  intro n N T
  obtain ⟨a,b⟩:=ᾗ C.le (show 1 ≤ n by omega)
  simp only[Ă] at a b
  have W:(P:ℝ) ≤ n:=by exact_mod_cast N
  have O:(n:ℝ)+1 ≤ 2*P:=by
   have:n+1 ≤ 2*P:=by omega
   exact_mod_cast this
  simp only[Int.cast_zero,ϟ]
  constructor
  ·refine ī ?_ a
   rw[B,ħ (by positivity) (by positivity)]; nlinarith
  ·refine b.trans ?_
   have h4:c/n ≤ c/P:=Ş C.le M W
   have h5:c/P+δ ≤ 1:=by
    rw[B]
    have e:c/P+c/(2*P)=(3/2)*c/P:=by field_simp; ring
    rw[e,ō M]; exact D
   linarith
 have G:=ady (Ý c) E J X 0 hd (by
  intro n N O
  have:=alq C.le (show 1 ≤ n by omega)
  simpa [Ă] using this)
 have F:‖∑ n∈Icc P m,æ (Ý c n)‖ ≤ 4*P/c:=by
  refine G.trans (ϐ ?_)
  rw[B]; field_simp; ring
 calc
  ‖∑ n ∈ Icc P m, æ (Ý c n)‖^2 ≤ (4*(P:ℝ)/c)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) F 2
  _ ≤ 4096*(P:ℝ) := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos C)]
    nlinarith [mul_nonneg M.le (sub_nonneg.mpr upper)]

/-- All scales above the phase frequency admit a uniform absolute constant after normalization. -/
lemma w843_large_dyadic {c : ℝ} {P m : ℕ} (cpos : 0 < c) (p₀ : 1 ≤ P)
    (left : P ≤ m) (right : m < 2*P) (scale : c ≤ P) (bound : (P:ℝ) ≤ 256*c^2) :
    ‖∑ n ∈ Icc P m, æ (Ý c n)‖ ≤ 64*Real.sqrt (P:ℝ) := by
 have hp : (1 : ℝ) ≤ P := by exact_mod_cast p₀
 have square : ‖∑ n ∈ Icc P m, æ (Ý c n)‖^2 ≤ 4096*(P:ℝ) := by
  rcases eq_or_lt_of_le left with rfl | many
  · simp only [Finset.Icc_self, Finset.sum_singleton, Η, one_pow]
    linarith
  rcases le_total (P:ℝ) (2*c) with near | far
  · exact w843_transition cpos p₀ (by omega) right scale near
  · exact w843_low_frequency cpos p₀ left right far bound
 calc
  ‖∑ n ∈ Icc P m, æ (Ý c n)‖ ≤ Real.sqrt (4096*(P:ℝ)) := Real.le_sqrt_of_sq_le square
  _ = 64*Real.sqrt (P:ℝ) := by
   rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4096)]
   norm_num

#print axioms w843_transition
#print axioms w843_low_frequency
#print axioms w843_large_dyadic
