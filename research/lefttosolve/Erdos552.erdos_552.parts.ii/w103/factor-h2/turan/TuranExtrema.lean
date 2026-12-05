import TuranComparison

/-! Define both extremal numbers by maximizing the directed edge count on the same order. -/
namespace Ramsey552.TuranExtrema
open EdgePentagons RegularOrders HostDeletion TuranComparison

private theorem total_nonnegative (n : Nat) (f : Nat→Int) (nonneg : ∀i<n,0≤f i) :
    0≤CutIncidence.total n f := by
  induction n with
  | zero => simp [CutIncidence.total]
  | succ n ih =>
    exact Int.add_nonneg (ih (fun i hi=>nonneg i (by omega))) (nonneg _ (by omega))

private theorem sum_nonnegative {n : Nat} (f : Fin n→Int) (nonneg : ∀i,0≤f i) : 0≤sumF f := by
  apply total_nonnegative
  intro i hi
  simp only [dif_pos hi];exact nonneg _

theorem directed_nonnegative {n : Nat} (G : Graph (Fin n)) : 0≤directed G := by
  unfold directed edges nbr
  apply sum_nonnegative
  intro u;apply sum_nonnegative
  intro v;unfold inc;split <;> omega

private theorem bounded_max {X : Type} (w : X→Int) (P : X→Prop) (any : ∃x,P x)
    (nonnegative : ∀x,P x → 0≤w x) (b : Nat) (cap : ∀x,P x → w x≤b) :
    ∃x, P x ∧ ∀y,P y → w y≤w x := by
  classical
  induction b with
  | zero =>
    obtain ⟨x,hx⟩ := any
    exact ⟨x,hx,fun y hy => Int.le_trans (cap y hy) (nonnegative x hx)⟩
  | succ b ih =>
    by_cases attain : ∃x,P x ∧ w x=(b+1:Nat)
    · obtain ⟨x,hx,top⟩ := attain
      exact ⟨x,hx,fun y hy => by rw [top];exact cap y hy⟩
    · apply ih
      intro x hx
      have low : w x≠(b+1:Nat) := fun e=>attain ⟨x,hx,e⟩
      have high := cap x hx
      omega

def empty (n : Nat) : Graph (Fin n) where
  adj _ _ := False
  symm := id
  loopless _ := id
  unique _ h := h.elim

private theorem empty_regular (n : Nat) : Degree (empty n) 0 := by
  intro x
  exact ⟨Fin.elim0,fun i=>i.elim0,fun y=>⟨False.elim,fun ⟨i,_⟩=>i.elim0⟩⟩

def IsRegular {n : Nat} (G : Graph (Fin n)) : Prop := ∃ k,Degree G k

theorem extremizer {n : Nat} (P : Graph (Fin n)→Prop) (any : ∃G,P G) :
    ∃G, P G ∧ ∀H,P H → directed H≤directed G :=
  bounded_max directed P any (fun G _=>directed_nonnegative G) (n*(n.sqrt+2))
    (fun G _=>by exact_mod_cast upper G)

noncomputable def extremalGraph (n : Nat) : Graph (Fin n) :=
  Classical.choose (extremizer (fun _ : Graph (Fin n)=>True) ⟨empty n,True.intro⟩)

noncomputable def regularExtremalGraph (n : Nat) : Graph (Fin n) :=
  Classical.choose (extremizer IsRegular ⟨empty n,0,empty_regular n⟩)

noncomputable def exDirected (n : Nat) := directed (extremalGraph n)
noncomputable def rexDirected (n : Nat) := directed (regularExtremalGraph n)

theorem ex_dominates {n : Nat} (G : Graph (Fin n)) : directed G≤exDirected n :=
  (Classical.choose_spec (extremizer (fun _ : Graph (Fin n)=>True) ⟨empty n,True.intro⟩)).2 G True.intro

theorem rex_dominates {n k : Nat} (H : Graph (Fin n)) (regular : Degree H k) :
    directed H≤rexDirected n :=
  (Classical.choose_spec (extremizer IsRegular ⟨empty n,0,empty_regular n⟩)).2 H ⟨k,regular⟩

theorem rex_le_ex (n : Nat) : rexDirected n≤exDirected n := ex_dominates _

/-- The directed edge counts give the same ratio as ordinary edge counts. For every
positive precision parameter d, ex/rex is eventually between 1 and 1+1/d. -/
theorem ratio_squeeze (primes : RelativePrimes) (d : Nat) :
    ∃ N, ∀ n≥N, 0<rexDirected n ∧ rexDirected n≤exDirected n ∧
      (d:Int)*exDirected n≤(d+1)*rexDirected n := by
  obtain ⟨N,large⟩ := all_large primes d
  obtain ⟨B,kbound⟩ := TruncatedOrders.asymptotic_degree primes 1 (by decide)
  let T := B+8
  refine ⟨N+T*T,?_⟩
  intro n hn
  have sqrtlarge : T≤n.sqrt := by
    by_cases ok : T≤n.sqrt
    · exact ok
    · have se := Nat.mul_self_le_mul_self (show n.sqrt+1≤T by omega)
      have upp : n<(n.sqrt+1)*(n.sqrt+1) := Nat.lt_succ_sqrt n
      omega
  obtain ⟨k,_,⟨H,reg⟩,h⟩ := kbound n (by dsimp [T] at sqrtlarge;omega)
  have spos : 0<n.sqrt := by dsimp [T] at sqrtlarge;omega
  have npos : 0<n := by
    by_cases z : n=0
    · subst n;contradiction
    · omega
  have kpos : 0<k := by dsimp [T] at sqrtlarge;simp only [Nat.one_mul,Nat.reduceAdd] at h;omega
  have re := rex_dominates H reg
  rw [regular_count H reg] at re
  have pos := Int.mul_pos (show 0<(n:Int) by omega) (show 0<(k:Int) by omega)
  obtain ⟨j,A,_,Aj,comp⟩ := large n (by omega)
  have lo := rex_le_ex n
  have scaled := Int.mul_le_mul_of_nonneg_left (rex_dominates A Aj) (show 0≤(d:Int)+1 by omega)
  have close := comp (extremalGraph n)
  change _*exDirected n≤_ at close
  exact ⟨by omega,lo,Int.le_trans close scaled⟩

#print axioms extremizer
#print axioms ratio_squeeze
end Ramsey552.TuranExtrema
