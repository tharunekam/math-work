module
public import QuadraticScale

@[expose] public section
namespace Erdos1191.CriticalTailCount
open Finset EndpointTriangle EndpointScale

/-- The labels of size at most G with near-quadratic lower endpoint. -/
def tail (b : ℕ → ℕ) (K G : ℕ) :=
  (Icc 1 G).filter (fun d => d^2≤K*b d*(Nat.log 4 d+1))

/-- One grid width certifies at least half as many actual short labels as
there are input marks, and its length times the population is at most 8U. -/
theorem many_close (b : ℕ → ℕ) (h : Consistent b) (E : Finset ℕ) (U : ℕ)
    (members : ∀ x∈E, Mark b x ∧ 0<x ∧ x≤U) (many : 2≤E.card) :
    ∃ G>0, U<G*E.card ∧ G*E.card≤8*U ∧
      E.card≤2*((Icc 1 G).filter (fun d => b d∈E)).card := by
  classical
  let s := E.card
  let g := U/(s-1)+1
  let G := 2*g
  have sp : 0<s-1 := by dsimp [s]; omega
  have gpos : 0<G := Nat.mul_pos (by decide) (Nat.succ_pos _)
  have pop : s≤U := by
    have sub : E⊆Icc 1 U := fun x hx => mem_Icc.mpr (members x hx).2
    simpa [s] using card_le_card sub
  have room : U<(s-1)*g := by
    dsimp [g]; rw [Nat.mul_add]
    have decomp := Nat.mod_add_div U (s-1)
    have rem := Nat.mod_lt U sp
    omega
  have cut : 2*(U/G)<s-1 := by
    by_contra! bad
    have small := Nat.mul_le_mul_right g bad
    have more := Nat.div_mul_le_self U G
    change U/G*(2*g)≤U at more
    nlinarith only [room,small,more]
  let D := (Icc 1 G).filter (fun d => b d∈E)
  have raw := GapCells.cells b h E U G gpos (fun x hx => ⟨(members x hx).1,(members x hx).2.2⟩)
  change s^2≤(U/G+1)*(s+2*D.card) at raw
  have paid : s≤2*D.card := by
    have size : 2*(U/G+1)≤s := by omega
    have mult := Nat.mul_le_mul_right (s+2*D.card) size
    by_contra! sparse
    have diff := Nat.mul_lt_mul_of_pos_left sparse (show 0<s by omega)
    nlinarith only [raw,mult,diff]
  have gap : g*(s-1)≤2*U := by
    have prod := Nat.div_mul_le_self U (s-1)
    dsimp [g]; rw [Nat.add_mul]; omega
  have upper := Nat.mul_le_mul_left g (show s≤2*(s-1) by dsimp [s] at *; omega)
  have left := Nat.mul_le_mul_right g (Nat.sub_le s 1)
  have extra := Nat.le_mul_of_pos_left (g*s) (by decide : 0<2)
  refine ⟨G,gpos,?_,?_,paid⟩
  · change U<2*g*s; nlinarith only [room,left,extra]
  · change 2*g*s≤8*U; nlinarith only [gap,upper]

private theorem power (n : ℕ) : ((2:ℕ)^n)^2=4^n := by
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; rfl
private theorem lin (j : ℕ) : j≤2^j := by
  induction j with
  | zero => decide
  | succ j ih =>
    have pos := Nat.pow_pos (a:=2) (n:=j) (by decide)
    rw [pow_succ]; omega

/-- Every positive lower mean forces at least a constant times G/log G actual
near-quadratic labels through arbitrarily large G. Both constants are uniform
in the code once the lower bound of its normalized means is fixed. -/
theorem cofinal (b : ℕ → ℕ) (h : Consistent b) (m J : ℕ)
    (means : ∀ n≥J,4^n≤m*value b (4^n)) (L : ℕ) :
    let K := 204865536*m^2+1
    ∃ G≥L, 0<G ∧ G≤(3201024*m^2)*(Nat.log 4 G+1)*(tail b K G).card := by
  classical
  intro K
  obtain ⟨j,late,jump⟩ := QuadraticScale.jumps b h m J means (J+L+1)
  let X := (4:ℕ)^j
  let U := (4:ℕ)^(j+2)
  let A := count b j
  let C := count b (j+2)
  let Q := 1042*m^2*(j+2)
  let E := markPrefix b U \ markPrefix b X
  have inc {i t : ℕ} (le : i≤t) : markPrefix b (4^i)⊆markPrefix b (4^t) := by
    intro x hx
    obtain ⟨⟨xp,low⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨xp,low.trans (Nat.pow_le_pow_right (by decide) le)⟩,xm⟩
  have card : E.card=C-A := card_sdiff_of_subset (inc (by omega))
  have first := CodeEnergy.count_lower b h J m (means J le_rfl)
  have apos : 0<A := by
    have prev : count b (J+1)≤A := card_le_card (inc (by omega))
    by_contra! dead
    have zero : count b (J+1)=0 := by omega
    simp [zero] at first
  change 2*A<C at jump
  have members (x) (hx : x∈E) : Mark b x ∧ X<x ∧ x≤U := by
    obtain ⟨hi,lo⟩ := mem_sdiff.mp hx
    obtain ⟨⟨xp,low⟩,xm⟩ := in_prefix.mp hi
    exact ⟨xm,by by_contra! small; exact lo (in_prefix.mpr ⟨⟨xp,small⟩,xm⟩),low⟩
  have xpos : 0<X := Nat.pow_pos (by decide)
  obtain ⟨G,gpos,stretches,short,mass⟩ := many_close b h E U
    (fun x hx => ⟨(members x hx).1,xpos.trans (members x hx).2.1,(members x hx).2.2⟩) (by omega)
  let D := (Icc 1 G).filter (fun d => b d∈E)
  change E.card≤2*D.card at mass
  have eq : U=16*X := by dsimp [U,X]; rw [pow_add (4:ℕ) j 2]; ring
  have compare : C≤2*E.card := by omega
  have small : G*C≤256*X := by
    have hyp := Nat.mul_le_mul_left G compare
    rw [eq] at short
    nlinarith only [hyp,short]
  have raw := CodeEnergy.count_lower b h (j+1) m (means _ (by omega))
  have low : X≤Q*C^2 := (Nat.pow_le_pow_right (n:=4) (by decide) (Nat.le_succ j)).trans raw
  have cpos : 0<C := by omega
  have coeff : G≤256*Q*C := by
    by_contra! bad
    have more := Nat.mul_lt_mul_of_pos_right bad cpos
    nlinarith only [low,small,more]
  have gcap : G^2 ≤ 65536*Q*X := by
    have sq := Nat.pow_le_pow_left small 2
    have low' := Nat.mul_le_mul_left (G^2) low
    have hi := Nat.mul_le_mul_left Q sq
    by_contra! bad
    have prod := Nat.mul_lt_mul_of_pos_left bad xpos
    nlinarith only [prod,low',hi]
  have es : E.card≤C := by omega
  have bound := FiniteDensity.population_square b h (j+2)
  change C^2≤4*U at bound
  have fcap : C≤8*2^j := by
    rw [eq] at bound
    by_contra! bad
    have sq := Nat.pow_lt_pow_left bad (by decide : 2≠0)
    rw [mul_pow,power] at sq
    change 8^2*X<C^2 at sq
    nlinarith only [bound,sq]
  have ghigh : 2^j≤G := by
    have more := Nat.mul_le_mul_left G (es.trans fcap)
    by_contra! bad
    have prod := Nat.mul_lt_mul_of_pos_right bad (Nat.pow_pos (a:=2) (n:=j) (by decide))
    have ident := power j
    rw [eq] at stretches
    change (2^j:ℕ)^2=X at ident
    nlinarith only [more,prod,stretches,ident,xpos]
  have gj : j<2*(Nat.log 4 G+1) := by
    by_contra! big
    have more := Nat.pow_le_pow_right (n:=2) (by decide) (show 2*(Nat.log 4 G+1)≤j by omega)
    rw [pow_mul] at more
    have top := Nat.lt_pow_succ_log_self (by decide : 1<4) G
    change 4^(Nat.log 4 G+1)≤2^j at more
    omega
  have sub : D⊆tail b K G := by
    intro d hd
    obtain ⟨range,member⟩ := mem_filter.mp hd
    have bx := (members (b d) member).2.1
    have ds := (Nat.pow_le_pow_left (mem_Icc.mp range).2 2).trans gcap
    let z := Nat.log 4 d+1
    have zp : 0<z := Nat.succ_pos _
    apply mem_filter.mpr
    refine ⟨range,?_⟩
    change d^2≤K*b d*z
    by_cases enough : 2*z≤j
    · have sh := Nat.lt_pow_succ_log_self (by decide : 1<4) d
      change d<4^z at sh
      have strict := Nat.pow_lt_pow_left sh (by decide : 2≠0)
      rw [←pow_mul,Nat.mul_comm z 2] at strict
      have up := ((strict.le.trans (Nat.pow_le_pow_right (by decide) enough)).trans bx.le)
      have extra := Nat.le_mul_of_pos_right (b d) zp
      have more := Nat.le_mul_of_pos_left (b d*z) (show 0<K by dsimp [K]; omega)
      rw [←Nat.mul_assoc] at more
      exact up.trans (extra.trans more)
    · have factor : j+2≤3*z := by omega
      have scale := Nat.mul_le_mul factor bx.le
      have growth := Nat.mul_le_mul_left (65536*1042*m^2) scale
      dsimp [Q] at ds
      dsimp [K]
      nlinarith only [ds,growth,Nat.zero_le (b d*z)]
  have biggest := card_le_card sub
  have tcount : C≤4*(tail b K G).card := by omega
  have value := Nat.mul_le_mul (show j+2≤3*(Nat.log 4 G+1) by omega) tcount
  have weighted := Nat.mul_le_mul_left (256*1042*m^2) value
  refine ⟨G,(show L≤j by omega).trans ((lin j).trans ghigh),gpos,?_⟩
  dsimp [Q] at coeff
  nlinarith only [weighted,coeff]

/-- The genuine H2 small-mean outcome still follows if the exceptional large
lower labels occur only o(G/log G) times up to G, for each fixed K. -/
theorem small_mean (b : ℕ → ℕ) (h : Consistent b)
    (rare : ∀ K c : ℕ, ∃ L : ℕ, ∀ G≥L, c*(Nat.log 4 G+1)*(tail b K G).card<G)
    (m U : ℕ) : ∃ N≥U, m*value b N<N := by
  by_contra none
  have lower (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) :=
    Nat.le_of_not_gt (fun bad => none ⟨4^n,hn.trans ((lin n).trans (Nat.pow_le_pow_left (by decide) n)),bad⟩)
  obtain ⟨L,thin⟩ := rare (204865536*m^2+1) (3201024*m^2)
  obtain ⟨G,large,_,full⟩ := cofinal b h m U lower L
  exact (Nat.not_lt_of_ge full) (thin G large)

end Erdos1191.CriticalTailCount
#print axioms Erdos1191.CriticalTailCount.many_close
#print axioms Erdos1191.CriticalTailCount.cofinal

#print axioms Erdos1191.CriticalTailCount.small_mean
