import RamseyRowBallCounting

namespace Erdos77RowBalls

/-- In a graph with red clique bound m, if every vertex has at most D
missing neighbors and every nonexceptional vertex has at most D−1,
the exceptional count can be kept in the Turán inequality. -/
theorem turan_with_marked_vertices {X : Type*} [Fintype X] (A : SimpleGraph X)
    [DecidableRel A.Adj] [DecidableEq X] (E : Finset X) {m D : ℕ}
    (mp : 0<m) (free : A.CliqueFree (m+1))
    (budget : ∀x,Aᶜ.degree x+bit (x∉E)≤D) :
    (Fintype.card X)^2 ≤ m*(D*Fintype.card X+E.card) := by
  classical
  let n:=Fintype.card X
  have degree (x : X) : A.degree x+Aᶜ.degree x+1=n := by
    rw [A.degree_compl]
    have h:=A.degree_lt_card_verts x
    dsimp only [n]
    omega
  have action : (∑x,A.degree x)+(∑x,Aᶜ.degree x)+n=n*n := by
    have h : (∑x : X,(A.degree x+Aᶜ.degree x+1))=∑_x : X,n :=
      Finset.sum_congr rfl (fun x _ => degree x)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      Nat.cast_id,mul_one,n] using h
  rw [A.sum_degrees_eq_twice_card_edges] at action
  have count : (∑x : X,bit (x∉E))+E.card=n := by
    have mix (x : X) : bit (x∉E)+bit (x∈E)=1 := by by_cases h:x∈E <;> simp [bit,h]
    have tot : (∑x : X,(bit (x∉E)+bit (x∈E)))=∑_x : X,(1:ℕ) :=
      Finset.sum_congr rfl (fun x _ => mix x)
    rw [Finset.sum_add_distrib] at tot
    have inside : (∑x : X,bit (x∈E))=E.card := by
      have subset : Finset.univ.filter (fun x : X => x∈E)=E := by ext x;simp
      exact (sum_bit_card Finset.univ (fun x : X => x∈E)).trans (congrArg Finset.card subset)
    rw [inside] at tot
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,mul_one,n] using tot
  have sumBudget : (∑x,Aᶜ.degree x)+(∑x : X,bit (x∉E))≤n*D := by
    have b : (∑x : X,(Aᶜ.degree x+bit (x∉E)))≤∑_x : X,D :=
      Finset.sum_le_sum (fun x _ => budget x)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,n] using b
  have cost : (∑x,Aᶜ.degree x)+n≤D*n+E.card := by rw [Nat.mul_comm D n];omega
  have bound:=turan_deficit A mp free
  change n^2+2*m*A.edgeFinset.card≤m*n^2 at bound
  have mul:=congrArg (fun z : ℕ => m*z) action
  have withoutEdges : n^2≤m*((∑x,Aᶜ.degree x)+n) := by nlinarith only [bound,mul]
  exact withoutEdges.trans (Nat.mul_le_mul_left m cost)

/-- Near equality in a genuinely mixed ball costs at least m−2 vertices,
independently of whether the ambient graph is Ramsey-critical. -/
theorem ProfileCertificate.mixed_cap {u v m D : ℕ} (cert : ProfileCertificate u v m D)
    (large : 3≤m) (pos : 0<D) (red : 0<u) (blue : 0<v) :
    u+v≤m*D+2 := by
  obtain ⟨h,rfl⟩ : ∃h,m=h+3 := ⟨m-3,by omega⟩
  have product : u+v≤u*v+1 := by
    obtain ⟨x,rfl⟩ : ∃x,u=x+1 := ⟨u-1,by omega⟩
    obtain ⟨y,rfl⟩ : ∃y,v=y+1 := ⟨v-1,by omega⟩
    nlinarith only [Nat.zero_le (x*y)]
  by_contra! high
  have window : (h+3)*(D+1)≤(u+v)+h := by nlinarith only [high]
  have cmp:=Nat.mul_le_mul_right (u+v) window
  have loss:=Nat.mul_le_mul_left (h+1) product
  have base:=Nat.mul_le_mul_left (h+3) pos
  have balance:=cert.balance
  nlinarith only [cmp,loss,base,balance,high]

/-- For radii at least half the clique cap, one charged exterior coordinate
on all but m vertices brings the one-color size below mD+2. -/
theorem marked_half_radius {u m D : ℕ} (marked : u^2≤m*(D*u+m)) (half : m≤2*D) :
    u≤m*D+1 := by
  by_contra! high
  have high' : m*D+2≤u := by omega
  have uu:=Nat.mul_le_mul_left u high'
  have gap:=Nat.mul_le_mul_left m half
  nlinarith only [marked,uu,gap,high']

end Erdos77RowBalls

#print axioms Erdos77RowBalls.turan_with_marked_vertices
#print axioms Erdos77RowBalls.ProfileCertificate.mixed_cap
#print axioms Erdos77RowBalls.marked_half_radius
