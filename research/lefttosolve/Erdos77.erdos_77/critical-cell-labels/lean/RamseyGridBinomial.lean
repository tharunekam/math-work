import Support
import Mathlib.Data.Nat.Choose.Bounds

namespace Erdos77Rules

open Finset

/-- The classical Erdős--Szekeres Pascal bound on every finite set. -/
theorem binomial_clique {V : Type*} (G : SimpleGraph V) (a b : ℕ) (s : Finset V)
    (enough : (a+b).choose a≤s.card) :
    (∃t⊆s,G.IsNClique (a+1) t) ∨ (∃t⊆s,Gᶜ.IsNClique (b+1) t) :=by
  classical
  induction a generalizing b s with
  | zero =>
    have one : 1≤s.card:=by simpa using enough
    obtain ⟨v,hv⟩:=Finset.card_pos.mp one
    exact Or.inl ⟨{v},Finset.singleton_subset_iff.mpr hv,
      SimpleGraph.isNClique_one.2 ⟨v,rfl⟩⟩
  | succ a iha =>
    induction b generalizing s with
    | zero =>
      have one : 1≤s.card:=by simpa using enough
      obtain ⟨v,hv⟩:=Finset.card_pos.mp one
      exact Or.inr ⟨{v},Finset.singleton_subset_iff.mpr hv,
        SimpleGraph.isNClique_one.2 ⟨v,rfl⟩⟩
    | succ b ihb =>
      have pos : 0<s.card:=(Nat.choose_pos (by omega : a+1≤a+1+(b+1))).trans_le enough
      obtain ⟨v,hv⟩:=Finset.card_pos.mp pos
      let A:=(s.erase v).filter (G.Adj v)
      let B:=(s.erase v).filter (fun w=>¬G.Adj v w)
      have partition : A.card+B.card=s.card-1:=by
        dsimp only [A,B]
        rw [Finset.card_filter_add_card_filter_not,Finset.card_erase_of_mem hv]
      have pascal : (a+1+(b+1)).choose (a+1)=
          (a+(b+1)).choose a+(a+1+b).choose (a+1) :=by
        rw [show a+1+(b+1)=(a+b+1)+1 by omega,Nat.choose_succ_succ,
          show a+(b+1)=a+b+1 by omega,show a+1+b=a+b+1 by omega]
      rw [pascal] at enough
      have room : (a+(b+1)).choose a≤A.card ∨ (a+1+b).choose (a+1)≤B.card:=by omega
      have subA : A⊆s:=fun w hw=>(Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      have subB : B⊆s:=fun w hw=>(Finset.mem_erase.mp (Finset.mem_filter.mp hw).1).2
      rcases room with red|blue
      · rcases iha (b+1) A red with ⟨t,ht,hit⟩|⟨t,ht,hit⟩
        · exact Or.inl ⟨insert v t,Finset.insert_subset hv (ht.trans subA),
            hit.insert (fun w hw=>(Finset.mem_filter.mp (ht hw)).2)⟩
        · exact Or.inr ⟨t,ht.trans subA,hit⟩
      · rcases ihb B blue with ⟨t,ht,hit⟩|⟨t,ht,hit⟩
        · exact Or.inl ⟨t,ht.trans subB,hit⟩
        · refine Or.inr ⟨insert v t,Finset.insert_subset hv (ht.trans subB),hit.insert ?_⟩
          intro w hw
          have z:=Finset.mem_filter.mp (ht hw)
          exact ⟨(Finset.mem_erase.mp z.1).1.symm,z.2⟩

theorem classicalRamsey_choose (a b : ℕ) :
    SimpleGraph.classicalRamsey (a+1) (b+1)≤(a+b).choose a :=by
  by_contra! large
  obtain ⟨G,red,blue⟩:=Erdos77Bounds.exists_ramseyFree_of_lt large
  rcases binomial_clique G a b univ (by simp) with ⟨t,_,hit⟩|⟨t,_,hit⟩
  · exact red t hit
  · exact blue t hit

theorem classicalRamsey_choose_sub {r k : ℕ} (hr : 0<r) (hk : 0<k) :
    SimpleGraph.classicalRamsey r k≤(k+r-2).choose (r-1) :=by
  have h:=classicalRamsey_choose (r-1) (k-1)
  rwa [show r-1+1=r by omega,show k-1+1=k by omega,
    show r-1+(k-1)=k+r-2 by omega] at h

end Erdos77Rules

#print axioms Erdos77Rules.binomial_clique
#print axioms Erdos77Rules.classicalRamsey_choose
#print axioms Erdos77Rules.classicalRamsey_choose_sub
