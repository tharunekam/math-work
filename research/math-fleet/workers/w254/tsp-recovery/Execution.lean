prelude
import Init.Omega
import Init.Data.List.Lemmas
import Init.Data.Nat.Lemmas

namespace W254

universe u v u' v'
variable {I : Type u} {S : Type v}

/-- A trace of exactly `ticks` legal instruction fetches and transitions. -/
inductive Steps (prog : List I) (pc : S → Nat) (step : I → S → S) : Nat → S → S → Prop where
  | zero (s : S) : Steps prog pc step 0 s s
  | more {k : Nat} {s t : S} {c : I} (fetch : prog[pc s]? = some c)
      (rest : Steps prog pc step k (step c s) t) : Steps prog pc step (k+1) s t

/-- Bounded execution, returning the state at the first failed fetch. -/
def evaluate (prog : List I) (pc : S → Nat) (step : I → S → S) : Nat → S → S
  | 0, s => s
  | k+1, s => match prog[pc s]? with
    | none => s
    | some c => evaluate prog pc step k (step c s)

variable {prog : List I} {pc : S → Nat} {step : I → S → S}

theorem Steps.single {s : S} {c : I} (h : prog[pc s]? = some c) :
    Steps prog pc step 1 s (step c s) := .more h (.zero _)

theorem Steps.trans {a b : Nat} {s t u : S} (first : Steps prog pc step a s t)
    (next : Steps prog pc step b t u) : Steps prog pc step (a+b) s u := by
  induction first with
  | zero => simpa using next
  | more hit _ ih => simpa only [Nat.succ_add] using Steps.more hit (ih next)

theorem Steps.eval_add {k : Nat} {s t : S} (h : Steps prog pc step k s t) (extra : Nat) :
    evaluate prog pc step (k+extra) s = evaluate prog pc step extra t := by
  induction h with
  | zero => simp
  | more hit _ ih => simpa only [Nat.succ_add,evaluate,hit] using ih

theorem eval_halted {s : S} (h : prog[pc s]? = none) (k : Nat) :
    evaluate prog pc step k s = s := by
  cases k with
  | zero => rfl
  | succ => simp [evaluate,h]

theorem Steps.eval_halted {k fuel : Nat} {s t : S} (h : Steps prog pc step k s t)
    (budget : k ≤ fuel) (halt : prog[pc t]? = none) : evaluate prog pc step fuel s = t := by
  obtain ⟨extra,rfl⟩ := Nat.exists_eq_add_of_le budget
  exact (h.eval_add extra).trans (W254.eval_halted halt extra)

/-- The sum of the costs of iterations 0 up to n−1. -/
def ticksThrough (cost : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ticksThrough cost n+cost n

theorem Steps.chain (state : Nat → S) (cost : Nat → Nat) (n : Nat)
    (iteration : ∀ i, i<n → Steps prog pc step (cost i) (state i) (state (i+1))) :
    Steps prog pc step (ticksThrough cost n) (state 0) (state n) := by
  induction n with
  | zero => exact .zero _
  | succ n ih =>
    exact (ih (fun i hi => iteration i (Nat.lt_trans hi (Nat.lt_succ_self n)))).trans
      (iteration n (Nat.lt_succ_self n))

theorem ticksThrough_le_mul (cost : Nat → Nat) (n bound : Nat) (h : ∀ i, i<n → cost i≤bound) :
    ticksThrough cost n≤n*bound := by
  induction n with
  | zero => simp [ticksThrough]
  | succ n ih =>
    rw [ticksThrough,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self n))))
      (h n (Nat.lt_succ_self n))

/-- Code at an absolute address is a contiguous slice of the surrounding program. -/
def FitsAt (prog : List I) (base : Nat) (block : List I) : Prop :=
  ∃ pre post : List I, pre.length=base ∧ prog=pre++(block++post)

theorem FitsAt.append (pre block post : List I) :
    FitsAt (pre++(block++post)) pre.length block := ⟨pre,post,rfl,rfl⟩

theorem FitsAt.whole (prog : List I) : FitsAt prog 0 prog := ⟨[],[],rfl,by simp⟩

theorem FitsAt.left {base : Nat} {a b : List I} (h : FitsAt prog base (a++b)) :
    FitsAt prog base a := by
  obtain ⟨pre,post,hpre,hprog⟩ := h
  exact ⟨pre,b++post,hpre,by simpa only [List.append_assoc] using hprog⟩

theorem FitsAt.right {base : Nat} {a b : List I} (h : FitsAt prog base (a++b)) :
    FitsAt prog (base+a.length) b := by
  obtain ⟨pre,post,hpre,hprog⟩ := h
  exact ⟨pre++a,post,by simp only [List.length_append,hpre],by simpa only [List.append_assoc] using hprog⟩

theorem FitsAt.fetch {base i : Nat} {block : List I} {c : I} (h : FitsAt prog base block)
    (hit : block[i]?=some c) : prog[base+i]?=some c := by
  obtain ⟨pre,post,rfl,rfl⟩ := h
  have hi : i<block.length := by
    by_cases good : i<block.length
    · exact good
    · have absent : block[i]?=none := List.getElem?_eq_none (by omega)
      rw [hit] at absent
      cases absent
  rw [List.getElem?_append_right (l₁:=pre) (l₂:=block++post) (i:=pre.length+i) (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,
    List.getElem?_append_left hi,hit]

/-- Transport each successful fetch and state transition to a second machine. -/
theorem Steps.embed {J : Type u'} {T : Type v'} {other : List J} {atPC : T → Nat}
    {next : J → T → T} (instruction : I → J) (state : S → T)
    (fetch : ∀ s c, prog[pc s]?=some c → other[atPC (state s)]?=some (instruction c))
    (commute : ∀ c s, next (instruction c) (state s)=state (step c s))
    {k : Nat} {s t : S} (trace : Steps prog pc step k s t) :
    Steps other atPC next k (state s) (state t) := by
  induction trace with
  | zero => exact .zero _
  | more hit _ ih =>
    exact .more (fetch _ _ hit) (by simpa only [commute] using ih)

#print axioms Steps.eval_halted
#print axioms Steps.chain
#print axioms FitsAt.fetch
#print axioms Steps.embed
end W254
