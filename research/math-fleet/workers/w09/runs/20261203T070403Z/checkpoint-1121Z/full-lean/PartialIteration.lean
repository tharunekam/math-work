import GlobalIteration

namespace MO121687.Full
open MvPolynomial

/-- A local merge is required only while at least cut lower inputs remain. -/
def MergeUntil {σ : Type*} (n cut : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (a z : Poly σ) (h : ℕ),
    pre.length+(h+1)=n → cut ≤ pre.length → 0<h →
    (∀ x ∈ pre, Positive x) → (∀ x ∈ pre, Below x a) → Positive a → Positive z →
    Below (F (pre++a::List.replicate h (a+z)))
      (F (pre++List.replicate (h+1) (a+C ((h:ℚ)/(h+1))*z)))

def TerminalBound {σ : Type*} (n r cut : ℕ) (F : List (Poly σ) → Poly σ) : Prop :=
  ∀ (pre : List (Poly σ)) (top : Poly σ) (h : ℕ), pre.length+h=n → pre.length=cut → 0<h →
    (∀ x∈pre, Positive x) → pre.Pairwise Below → (∀ x∈pre, Below x top) → Positive top →
    Below (F (pre++List.replicate h top))
      ((C (1/(n:ℚ))*(pre++List.replicate h top).sum)^r)

private theorem collapse_until {σ : Type*} {n r cut : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeUntil n cut F) (terminal : TerminalBound n r cut F)
    (pre : List (Poly σ)) (top : Poly σ) (h : ℕ)
    (hn : pre.length+h=n) (hc : cut ≤ pre.length) (hh : 0<h) (ht : Positive top)
    (hp : ∀ x ∈ pre, Positive x) (hs : pre.Pairwise Below) (hb : ∀ x ∈ pre, Below x top) :
    Below (F (pre++List.replicate h top)) ((C (1/(n:ℚ))*(pre++List.replicate h top).sum)^r) := by
  induction pre using List.reverseRecOn generalizing top h with
  | nil => exact terminal [] top h hn (by simp at hc; simp [hc]) hh hp hs hb ht
  | append_singleton pre a ih =>
    by_cases he : (pre++[a]).length = cut
    · exact terminal _ _ _ hn he hh hp hs hb ht
    have hlen : (pre++[a]).length=pre.length+1 := by simp
    have pn : pre.length+(h+1)=n := by omega
    have pcut : cut ≤ pre.length := by omega
    have ha := hp a (by simp)
    have hba := hb a (by simp)
    have ppos : ∀ x∈pre, Positive x := fun x hx => hp x (by simp [hx])
    have hpa : ∀ x∈pre, Below x a :=
      fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp)
    let z := top-a
    let p : ℚ := (h:ℚ)/(h+1)
    let u := a+C p*z
    have hz : Positive z := (below_iff _ _).mp hba
    have hz' : Positive (C p*z) := (Positive.const (by dsimp [p]; positivity)).mul hz
    have hau : Below a u := by rw [below_iff]; simpa [u] using hz'
    have hstep := step pre a z h pn pcut hh ppos hpa ha hz
    have hadd : a+z=top := by dsimp [z]; ring
    rw [hadd] at hstep
    have H := ih u (h+1) pn pcut (by omega) (ha.add hz') ppos
      (List.pairwise_append.mp hs).1 (fun x hx => (hpa x hx).trans hau)
    have heq : ((pre++[a])++List.replicate h top).sum = (pre++List.replicate (h+1) u).sum := by
      have hh := merge_sum a z h
      rw [hadd] at hh
      change a+h • top = (h+1) • u at hh
      simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero,List.sum_replicate,add_assoc,hh]
    rw [heq]
    simpa [List.append_assoc] using hstep.trans H

/-- With cut=2 only the three-level endpoint needs a direct certificate;
the largest averaging group used has n-2 labels. -/
theorem global_average_until {σ : Type*} {n r cut : ℕ} {F : List (Poly σ) → Poly σ}
    (step : MergeUntil n cut F) (terminal : TerminalBound n r cut F)
    (xs : List (Poly σ)) (hlen : xs.length=n) (hcut : cut < n)
    (hp : ∀ x∈xs, Positive x) (hs : xs.Pairwise Below) :
    Below (F xs) ((C (1/(n:ℚ))*xs.sum)^r) := by
  induction xs using List.reverseRecOn with
  | nil => simp at hlen; omega
  | append_singleton pre a _ =>
    have hlen' : pre.length+1 = n := by simpa using hlen
    simpa only [List.replicate_one] using
      collapse_until step terminal pre a 1 hlen' (by omega) (by decide) (hp a (by simp))
        (fun x hx => hp x (by simp [hx])) (List.pairwise_append.mp hs).1
        (fun x hx => (List.pairwise_append.mp hs).2.2 x hx a (by simp))

#print axioms global_average_until
end MO121687.Full
