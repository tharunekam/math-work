import W51FiniteGateGraph
import W51GateLanguage

namespace W51.FiniteGateGraph

/-- Independent loop choices realize every infinite Boolean signal at one
fixed arithmetic progression of observation times. All paths begin at the
same recurring vertex. -/
theorem realize {E : Nat → Nat → Prop} {label : Nat → Bool} {v L k : Nat}
    (short : k<L) (u w : Walk E v v L) (diff : label (u.vertex k) ≠ label (w.vertex k))
    (bits : Nat → Bool) :
    ∃ y : Nat → Nat, y 0=v ∧ (∀ t, E (y t) (y (t+1))) ∧
      ∀ j, label (y (j*L+k)) = bits j := by
  let chosen (j : Nat) := if label (u.vertex k)=bits j then u else w
  have sample (j : Nat) : label ((chosen j).vertex k)=bits j := by
    by_cases eq : label (u.vertex k)=bits j
    · simpa only [chosen,if_pos eq] using eq
    · simp only [chosen,if_neg eq]
      cases a : label (u.vertex k) <;> cases b : label (w.vertex k) <;>
        cases c : bits j <;> simp_all
  let y (t : Nat) := (chosen (t/L)).vertex (t%L)
  have pos : 0<L := by omega
  have read (j i : Nat) (h : i<L) : y (i+j*L) = (chosen j).vertex i := by
    unfold y
    rw [Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt h,Nat.zero_add,
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h]
  refine ⟨y,?_,?_,?_⟩
  · simpa [y] using (chosen 0).first
  · intro t
    let j := t/L
    let i := t%L
    have decomp : i+j*L=t := by
      rw [Nat.mul_comm]
      exact Nat.mod_add_div t L
    have hi : i<L := Nat.mod_lt _ pos
    rw [← decomp,read j i hi]
    by_cases interior : i+1<L
    · rw [show i+j*L+1=(i+1)+j*L by omega,read j (i+1) interior]
      exact (chosen j).step i hi
    · have last : i+1=L := by omega
      rw [show i+j*L+1=0+(j+1)*L by rw [Nat.succ_mul]; omega,
        read (j+1) 0 pos,(chosen (j+1)).first]
      have endAt : (chosen j).vertex (i+1)=v := by rw [last,(chosen j).last]
      simpa only [endAt] using (chosen j).step i hi
  · intro j
    rw [Nat.add_comm,read j k short]
    exact sample j

/-- In a finite graph carrying any tail of the physical effective gate, an
eventually periodic center would force the graph's output language to contain
all infinite binary signals sampled at uniformly spaced times. -/
theorem physical_universal_samples (s : Nat → Int → Bool)
    (start : ∀ i, s 0 i=decide (i=0)) (update : W51.Word13.Evolves s)
    (center : W51.GateLanguage.EventuallyPeriodic (fun t => s t 0))
    (N n : Nat) (E : Nat → Nat → Prop) (label : Nat → Bool) (x : Nat → Nat)
    (bound : ∀ t, x t<n) (actual : ∀ t, E (x t) (x (t+1)))
    (readout : ∀ t, label (x t)=(s (N+t) 0 || s (N+t) 1)) :
    ∃ v L k, k<L ∧ ∀ bits : Nat → Bool, ∃ y : Nat → Nat,
      y 0=v ∧ (∀ t, y t<n) ∧ (∀ t, E (y t) (y (t+1))) ∧ ∀ j, label (y (j*L+k))=bits j := by
  have ap (T p : Nat) (hp : 0<p) : ∃ t, T≤t ∧ label (x (t+p)) ≠ label (x t) := by
    apply Classical.byContradiction
    intro fails
    apply W51.GateLanguage.physical_gate_aperiodic s start update center
    refine ⟨N+T,p,hp,?_⟩
    intro t ht
    have a : N+(t-N)=t := by omega
    have b : N+(t-N+p)=t+p := by omega
    calc
      _ = label (x (t-N+p)) := by rw [readout,b]
      _ = label (x (t-N)) := Classical.byContradiction (fun mismatch => fails ⟨t-N,by omega,mismatch⟩)
      _ = _ := by rw [readout,a]
  let R (a b : Nat) := a<n ∧ b<n ∧ E a b
  have path (t : Nat) : R (x t) (x (t+1)) := ⟨bound t,bound (t+1),actual t⟩
  obtain ⟨v,L,k,short,u,w,diff⟩ := two_loops n R label x bound path ap
  refine ⟨v,L,k,short,fun bits => ?_⟩
  obtain ⟨y,first,steps,samples⟩ := realize short u w diff bits
  exact ⟨y,first,fun t => (steps t).1,fun t => (steps t).2.2,samples⟩

#print axioms realize
#print axioms physical_universal_samples
end W51.FiniteGateGraph
