import MovingTrace

namespace Rule30MovingTrace

/-- The two time words recover every negative initial coordinate. -/
theorem reconstruct_seed (seed : Int → Bool) (n : Nat) :
    ∀t, back (fun t=>evolve seed t 0) (fun t=>evolve seed t (-1)) n t =
      evolve seed t (-(n:Int)) := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => intro t; rfl
    | succ m =>
      cases m with
      | zero => intro t; rfl
      | succ j =>
        intro t
        change xor (back _ _ j (t+1)) (back _ _ (j+1) t || back _ _ j t)=_
        rw [ih j (by omega) (t+1),ih (j+1) (by omega) t,ih j (by omega) t]
        change xor (xor (evolve seed t (-(j:Int)-2)) (evolve seed t (-(j:Int)-1) || evolve seed t (-(j:Int))))
          (evolve seed t (-((j+1:Nat):Int)) || evolve seed t (-(j:Int)))=evolve seed t (-((j+2:Nat):Int))
        rw [show -(j:Int)-2= -((j+2:Nat):Int) by omega,
          show -(j:Int)-1= -((j+1:Nat):Int) by omega]
        exact inverse_xor _ _

theorem traces_determine_left {s r : Int → Bool} (h0 : ∀t, evolve s t 0=evolve r t 0)
    (h1 : ∀t, evolve s t (-1)=evolve r t (-1)) (n : Nat) : s (-(n:Int))=r (-(n:Int)) := by
  have su := reconstruct_seed s n 0
  have ru := reconstruct_seed r n 0
  change back (fun t=>evolve s t 0) (fun t=>evolve s t (-1)) n 0 = s (-(n:Int)) at su
  change back (fun t=>evolve r t 0) (fun t=>evolve r t (-1)) n 0 = r (-(n:Int)) at ru
  rw [funext h0,funext h1] at su
  exact su.symm.trans ru

/-- Recovering offset n looks ahead only floor(n/2) time steps. -/
theorem finite_lookahead (u v a b : Nat → Bool) (p n : Nat) (hu : ∀t<p,u t=a t)
    (hv : ∀t<p,v t=b t) : ∀t, t+n/2<p → back u v n t=back a b n t := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero =>
      intro t ht
      exact hu t (by omega)
    | succ m =>
      cases m with
      | zero =>
        intro t ht
        exact hv t (by omega)
      | succ j =>
        intro t ht
        change xor (back u v j (t+1)) (back u v (j+1) t || back u v j t) =
          xor (back a b j (t+1)) (back a b (j+1) t || back a b j t)
        rw [ih j (by omega) (t+1) (by omega),ih (j+1) (by omega) t (by omega),
          ih j (by omega) t (by omega)]

end Rule30MovingTrace
#print axioms Rule30MovingTrace.reconstruct_seed
#print axioms Rule30MovingTrace.traces_determine_left
#print axioms Rule30MovingTrace.finite_lookahead
