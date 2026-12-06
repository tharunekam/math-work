import W51WaveHorizon
import W51Word13Physical

/-! Long black runs exclude center periods through a staggered strip.
The masked adjacent-column argument and the four-tick horizon for each
already-formed pair are due to the Rule30PrizeKit. The seven-tick family is already published as Rule30PulseRelay.black_period
with seven and nineBuilds, and in Rule30SparseWhitePeriods. This
local formulation also exposes its agreement premise for subsequent
numerical improvements. -/

namespace W51.WavePeriod
open W51.SevenHistory W51.BlackWave W51.WaveHorizon

private theorem cancel_right {a b z : Bool} (same : xor a z=xor b z) : b=a := by
  cases a <;> cases b <;> cases z <;> simp_all

theorem excludes_of_agreement (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T A P r j : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0) (run : EndRun s A r 0)
    (proper : r<P) (covered : P-r≤4*j)
    (horizon : ∀ U V, EndRun s U r 0 → EndRun s V r 0 →
      (∀ t, s (U+r+t) 0=s (V+r+t) 0) → ∀ t, t<4*j → s (U+r+t) 1=s (V+r+t) 1) : False := by
  have pos : 0<P := by omega
  have rep (q d : Nat) : s (A+q*P+d) 0=s (A+d) 0 := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,show A+(q*P+P)+d=(A+q*P+d)+P by omega,periodic _ (by omega),ih]
  have copies (q : Nat) : EndRun s (A+q*P) r 0 := by
    refine ⟨?_,?_⟩
    · intro t lo hi
      let d := t-(A+q*P)
      have where_ : t=A+q*P+d := by dsimp [d]; omega
      rw [where_,rep]
      exact run.1 (A+d) (by omega) (by dsimp [d]; omega)
    · rw [rep]
      exact run.2
  have observed (t : Nat) (ht : A+r≤t) :
      (s (t+P) 0 || s (t+P) 1)=(s t 0 || s t 1) := by
    rw [periodic t (by omega)]
    cases color : s t 0 with
    | true => rfl
    | false =>
      simp only [Bool.false_or]
      let q := (t-(A+r))/P
      let d := (t-(A+r))%P
      have dm := Nat.div_add_mod (t-(A+r)) P
      change P*q+d=t-(A+r) at dm
      rw [Nat.mul_comm P q] at dm
      have time_ : A+q*P+r+d=t := by omega
      have following : A+(q+1)*P+r+d=t+P := by rw [Nat.succ_mul]; omega
      have inside : d<P := Nat.mod_lt _ pos
      have early : d<P-r := by
        apply Nat.lt_of_not_ge
        intro late
        have black := (copies (q+1)).1 t (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
        rw [black] at color
        contradiction
      have same (n : Nat) : s (A+q*P+r+n) 0=s (A+(q+1)*P+r+n) 0 := by
        rw [Nat.succ_mul,show A+(q*P+P)+r+n=(A+q*P+r+n)+P by omega,periodic _ (by omega)]
      have east := horizon (A+q*P) (A+(q+1)*P) (copies q) (copies (q+1)) same d (by omega)
      rw [time_,following] at east
      exact east.symm
  apply W51.Word13.no_west_pair s start update (A+r) P pos
  · intro t ht
    have old := update t 0
    have new_ := update (t+P) 0
    change s (t+1) 0=xor (s t (-1)) (s t 0 || s t 1) at old
    change s (t+P+1) 0=xor (s (t+P) (-1)) (s (t+P) 0 || s (t+P) 1) at new_
    rw [observed t ht,show t+P+1=(t+1)+P by omega,periodic _ (by omega),old] at new_
    exact cancel_right new_
  · intro t ht
    exact periodic t (by omega)

theorem excludes (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T A P r j : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0) (run : EndRun s A r 0)
    (proper : r<P) (long : 7*j+2≤r) (covered : P-r≤4*j) : False :=
  excludes_of_agreement s start update T A P r j onset periodic run proper covered
    (fun U V ru rv same t ht => physical s s update update U V r j 0 0 ru rv long same t ht)

/-- Any white-ended black run of length r in an eventual period P must
satisfy the negation of this numerical condition. -/
theorem excludes_rounded (s : Nat → Int → Bool) (start : ∀ i, s 0 i=decide (i=0))
    (update : Evolves s) (T A P r : Nat) (onset : T≤A)
    (periodic : ∀ t, T≤t → s (t+P) 0=s t 0) (run : EndRun s A r 0)
    (proper : r<P) (long : 7*((P-r+3)/4)+2≤r) : False :=
  excludes s start update T A P r ((P-r+3)/4) onset periodic run proper long (by omega)

#print axioms excludes_of_agreement
#print axioms excludes
#print axioms excludes_rounded
end W51.WavePeriod
