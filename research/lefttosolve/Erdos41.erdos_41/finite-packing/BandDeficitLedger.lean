module
prelude
public import Init.Data.List.Pairwise
public import Init.Data.List.Perm
public import Init.Data.List.Nat.Sum
public import Init.Omega

@[expose] public section
namespace Erdos41.BandDeficitLedger

/-- A matching whose edge totals all lie in one translated interval. -/
def Band (row miss : List Nat) (edges : List (List Nat)) (r t w : Nat) : Prop :=
  (miss++edges.flatten).Perm row ∧
  ∀ e ∈ edges, e.length=r ∧ t≤e.sum ∧ e.sum≤t+w

private theorem lower (edges : List (List Nat)) (r t w : Nat)
    (ok : ∀ e ∈ edges, e.length=r ∧ t≤e.sum ∧ e.sum≤t+w) :
    edges.flatten.length=r*edges.length ∧ edges.length*t≤edges.flatten.sum := by
  induction edges with
  | nil => simp
  | cons e es ih =>
    have head := ok e (by simp)
    have tail := ih fun f hf => ok f (by simp [hf])
    simp only [List.flatten_cons,List.length_append,List.sum_append_nat,
      List.length_cons,head.1,tail.1,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

private theorem mem_le (e : List Nat) {z : Nat} (hm : z∈e) : z≤e.sum := by
  induction e with
  | nil => simp at hm
  | cons y ys ih =>
    rcases List.mem_cons.mp hm with h | h
    · simp only [List.sum_cons]; omega
    · have a := ih h
      simp only [List.sum_cons]; omega

/-- Every covered site is paid for by the actual prefix mass plus one
full band-width per edge; the source of the band can be chosen arbitrarily. -/
theorem paid (row miss : List Nat) (edges : List (List Nat)) (r t w x : Nat)
    (b : Band row miss edges r t w) (covered : x∈edges.flatten) :
    (row.length-miss.length)*x ≤ r*row.sum + (row.length-miss.length)*w := by
  obtain ⟨p,ok⟩ := b
  obtain ⟨e,he,mem⟩ := List.mem_flatten.mp covered
  have ax := mem_le e mem
  have endpoint := (ok e he).2.2
  have paid := (lower edges r t w ok).2
  have len := (lower edges r t w ok).1
  have lp := p.length_eq
  have sp := p.sum_nat
  simp only [List.length_append,len] at lp
  simp only [List.sum_append_nat] at sp
  have ct : row.length-miss.length = r*edges.length := by omega
  have shade := Nat.mul_le_mul_left edges.length (show x ≤ t+w by omega)
  rw [Nat.mul_add] at shade
  have cover : edges.length*x≤row.sum+edges.length*w := by omega
  have m := Nat.mul_le_mul_left r cover
  rw [Nat.mul_add] at m
  rw [ct,Nat.mul_assoc,Nat.mul_assoc]
  exact m

/-- An optimal matching at a prefix that misses s sites supplies a nearby
covered endpoint; the predecessor chosen 2(s+1) ranks earlier lies below it. -/
theorem chain_step (n u last s sPrev older : Nat)
    (at_n : n≤last+s) (end_n : last≤n)
    (step : n=u+2*(s+1)) (at_u : u≤older+sPrev) (end_u : older≤u) :
    older<last ∧ last-older ≤ 2*(s+1)+sPrev := by omega

end Erdos41.BandDeficitLedger
#print axioms Erdos41.BandDeficitLedger.paid
#print axioms Erdos41.BandDeficitLedger.chain_step
