import W51RecurringFork

namespace W51.SpatialFork

open W51.GateLanguage W51.StrobedStrip W51.RecurringFork

/-- Contents of the d+1 eastern cells immediately adjoining the center. -/
def eastRow (s : Nat → Int → Bool) (t d : Nat) : Nat :=
  pack (fun i => s t ((i+1 : Nat) : Int)) (d+1)

private theorem single_step (s : Nat → Int → Bool) (update : W51.Word13.Evolves s)
    (t u d : Nat) (center : s t 0=s u 0) (same : eastRow s t d=eastRow s u d)
    (changed : eastRow s (t+1) d≠eastRow s (u+1) d) :
    s t ((d+1 : Nat) : Int)=false ∧ s t ((d+2 : Nat) : Int)≠s u ((d+2 : Nat) : Int) := by
  have old := (pack_ext (d+1) _ _).mp same
  have cannot (blocked : s t ((d+1 : Nat) : Int)=true ∨
      s t ((d+2 : Nat) : Int)=s u ((d+2 : Nat) : Int)) : False := by
    apply changed
    apply (pack_ext (d+1) _ _).mpr
    intro i hi
    change s (t+1) ((i+1 : Nat) : Int)=s (u+1) ((i+1 : Nat) : Int)
    rw [update,update]
    have mid := old i hi
    have left : s t (((i+1 : Nat) : Int)-1)=s u (((i+1 : Nat) : Int)-1) := by
      cases i with
      | zero => exact center
      | succ j =>
        simpa only [show (((j+1+1 : Nat) : Int)-1)=((j+1 : Nat) : Int) by omega] using old j (by omega)
    rw [left]
    congr 1
    change (s t ((i+1 : Nat) : Int) || s t (((i+1 : Nat) : Int)+1)) =
      (s u ((i+1 : Nat) : Int) || s u (((i+1 : Nat) : Int)+1))
    rw [show (((i+1 : Nat) : Int)+1)=((i+2 : Nat) : Int) by omega]
    by_cases inside : i<d
    · rw [show s t ((i+1 : Nat) : Int)=s u ((i+1 : Nat) : Int) from mid,
        show s t ((i+2 : Nat) : Int)=s u ((i+2 : Nat) : Int) from old (i+1) (by omega)]
    · have eq : i=d := by omega
      subst i
      change s t ((d+1 : Nat) : Int)=s u ((d+1 : Nat) : Int) at mid
      rcases blocked with black|far
      · rw [←mid,black]; rfl
      · rw [mid,far]
  constructor
  · cases c : s t ((d+1 : Nat) : Int) with
    | false => rfl
    | true => exact False.elim (cannot (Or.inl c))
  · exact fun e => cannot (Or.inr e)

/-- If the center has a clock, then at every eastern depth there is one
fixed clock phase and one fixed eastern row prefix, ending in white,
which occurs arbitrarily late with either color in its next spatial cell. -/
theorem physical_extensions (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (N p : Nat) (hp : 0<p) (center : Repeats (fun t => s t 0) N p) (d : Nat) :
    ∃ r w, r<p ∧ w<2^(d+1) ∧ ∀ T (z : Bool), ∃ t, T≤t ∧ t%p=r ∧
      eastRow s (N+t) d=w ∧ s (N+t) ((d+1 : Nat) : Int)=false ∧
      s (N+t) ((d+2 : Nat) : Int)=z := by
  let row (i : Nat) := eastRow s (N+i) d
  let code (i : Nat) := i%p + p*row i
  have low (i : Nat) : code i%p=i%p := by simp only [code,Nat.add_mul_mod_self_left,Nat.mod_mod]
  have high (i : Nat) : code i/p=row i := by
    change (i%p+p*row i)/p=row i
    rw [Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (Nat.mod_lt i hp),Nat.zero_add]
  have range (i : Nat) : code i<p*2^(d+1) := by
    have small : row i<2^(d+1) := pack_bound _ _
    have big := Nat.mul_le_mul_left p (show row i+1≤2^(d+1) by omega)
    rw [Nat.mul_succ] at big
    have := Nat.mod_lt i hp
    dsimp [code]; omega
  have wrap (r k : Nat) : s (N+(r+p*k)) 0=s (N+r) 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have next : s (N+r+p*k+p) 0=s (N+r+p*k) 0 := center (N+r+p*k) (by omega)
      calc
        s (N+(r+p*(k+1))) 0 = s (N+r+p*k+p) 0 := congrArg (fun t => s t 0) (by rw [Nat.mul_succ]; omega)
        _ = s (N+r+p*k) 0 := next
        _ = s (N+r) 0 := by simpa only [Nat.add_assoc] using ih
  have phase (i : Nat) : s (N+i) 0=s (N+i%p) 0 := by
    have h := wrap (i%p) (i/p)
    rwa [Nat.mod_add_div] at h
  let label (v : Nat) := s (N+v%p) 0 || (v/p%2==1)
  have read (i : Nat) : label (code i)=(s (N+i) 0 || s (N+i) 1) := by
    unfold label
    rw [low,high,←phase]
    unfold row eastRow
    rw [pack,Nat.add_mul_mod_self_left]
    cases s (N+i) 1 <;> rfl
  let P (T v : Nat) := ∀ z : Bool, ∃ t, T≤t ∧ code t=v ∧
    s (N+t) ((d+1 : Nat) : Int)=false ∧ s (N+t) ((d+2 : Nat) : Int)=z
  have down (t u j : Nat) (le : t≤u) (h : P u j) : P t j := by
    intro z
    obtain ⟨i,late,e,a,b⟩ := h z
    exact ⟨i,by omega,e,a,b⟩
  have atTime (T : Nat) : ∃ v, v<p*2^(d+1) ∧ P T v := by
    let x (i : Nat) := code (T+i)
    have ap (A q : Nat) (hq : 0<q) : ∃ i, A≤i ∧ label (x (i+q))≠label (x i) := by
      apply Classical.byContradiction
      intro miss
      apply physical_gate_aperiodic s start update ⟨N,p,hp,center⟩
      refine ⟨N+T+A,q,hq,?_⟩
      intro t late
      let i := t-(N+T)
      have bound : A≤i := by dsimp [i]; omega
      have lo : N+(T+i)=t := by dsimp [i]; omega
      have hi : N+(T+(i+q))=t+q := by omega
      have eq : label (x (i+q))=label (x i) := Classical.byContradiction (fun h => miss ⟨i,bound,h⟩)
      simpa only [x,read,lo,hi] using eq
    obtain ⟨a,b,same,diff⟩ := fork _ x label (fun i => range _) ap
    let t := T+a
    let u := T+b
    change code t=code u at same
    change code (t+1)≠code (u+1) at diff
    have phases := congrArg (fun v : Nat => v%p) same
    change code t%p=code u%p at phases
    rw [low,low] at phases
    have rows := congrArg (fun v : Nat => v/p) same
    change code t/p=code u/p at rows
    rw [high,high] at rows
    have next : eastRow s ((N+t)+1) d≠eastRow s ((N+u)+1) d := by
      intro equal
      apply diff
      change (t+1)%p+p*row (t+1)=(u+1)%p+p*row (u+1)
      have nxt : (t+1)%p=(u+1)%p := by rw [Nat.add_mod t,Nat.add_mod u,phases]
      rw [nxt]
      exact congrArg (fun y : Nat => (u+1)%p+p*y) equal
    have cent : s (N+t) 0=s (N+u) 0 := (phase t).trans ((congrArg (fun v => s (N+v) 0) phases).trans (phase u).symm)
    obtain ⟨white,ne⟩ := single_step s update (N+t) (N+u) d cent rows next
    have endEq := (pack_ext (d+1) _ _).mp rows d (by omega)
    change s (N+t) ((d+1 : Nat) : Int)=s (N+u) ((d+1 : Nat) : Int) at endEq
    refine ⟨code t,range t,fun z => ?_⟩
    by_cases h : s (N+t) ((d+2 : Nat) : Int)=z
    · exact ⟨t,Nat.le_add_right _ _,rfl,white,h⟩
    · have other : s (N+u) ((d+2 : Nat) : Int)=z := by
        cases e : s (N+t) ((d+2 : Nat) : Int) <;> cases f : s (N+u) ((d+2 : Nat) : Int) <;>
          cases z <;> simp_all
      exact ⟨u,Nat.le_add_right _ _,same.symm,endEq.symm.trans white,other⟩
  obtain ⟨v,_,all⟩ := finite_choice (p*2^(d+1)) P down atTime
  obtain ⟨t,_,e,_,_⟩ := all 0 false
  have bound : v/p<2^(d+1) := by rw [←e,high]; exact pack_bound _ _
  refine ⟨v%p,v/p,Nat.mod_lt _ hp,bound,fun T z => ?_⟩
  obtain ⟨j,late,eq,white,last⟩ := all T z
  exact ⟨j,late,(low j).symm.trans (congrArg (fun a : Nat => a%p) eq),
    (high j).symm.trans (congrArg (fun a : Nat => a/p) eq),white,last⟩

#print axioms physical_extensions
end W51.SpatialFork
