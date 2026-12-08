module
public import ColoredGaps
public import QuadraticScale
public import Mathlib.Data.Nat.ModEq

@[expose] public section
namespace Erdos1191.ChromaticThreshold
open Finset EndpointTriangle EndpointScale

/-- The finite grid still returns at least half the population in genuine
monochromatic short labels after the width is enlarged by the color count. -/
theorem grid {q : ℕ} (b : ℕ → ℕ) (h : Consistent b) (χ : ℕ → Fin q)
    (E : Finset ℕ) (U : ℕ) (members : ∀ x∈E, Mark b x ∧ 0<x ∧ x≤U) (many : 4*q≤E.card) :
    ∃ G>0, G*E.card≤16*q*U ∧
      E.card≤2*((Icc 1 G).filter (fun d => b d∈E ∧ χ (b d)=χ (b d+d))).card := by
  classical
  let s := E.card
  let g := U/(s-1)+1
  let G := 4*q*g
  have qpos : 0<q := by have := (χ 0).isLt; omega
  have sp : 0<s-1 := by dsimp [s]; omega
  have gp : 0<G := Nat.mul_pos (Nat.mul_pos (by decide) qpos) (Nat.succ_pos _)
  have pop : s≤U := by
    have sub : E⊆Icc 1 U := fun x hx => mem_Icc.mpr (members x hx).2
    simpa [s] using card_le_card sub
  have room : U<(s-1)*g := by
    dsimp [g]; rw [Nat.mul_add]
    have decomp := Nat.mod_add_div U (s-1)
    have rem := Nat.mod_lt U sp
    omega
  have cut : 4*q*(U/G)<s-1 := by
    by_contra! bad
    have small := Nat.mul_le_mul_right g bad
    have more := Nat.div_mul_le_self U G
    change U/G*(4*q*g)≤U at more
    nlinarith only [room,small,more]
  let D := (Icc 1 G).filter (fun d => b d∈E ∧ χ (b d)=χ (b d+d))
  have raw := ColoredGaps.cells b h χ E U G gp (fun x hx => ⟨(members x hx).1,(members x hx).2.2⟩)
  change s^2≤q*(U/G+1)*(s+2*D.card) at raw
  have paid : s≤2*D.card := by
    change 4*q≤s at many
    have size : 2*(q*(U/G+1))≤s := by
      have le : 4*q*(U/G)≤s := cut.le.trans (Nat.sub_le ..)
      nlinarith only [le,many]
    have mult := Nat.mul_le_mul_right (s+2*D.card) size
    by_contra! sparse
    have diff := Nat.mul_lt_mul_of_pos_left sparse (show 0<s by omega)
    nlinarith only [raw,mult,diff]
  have remainder : g*(s-1)≤2*U := by
    have prod := Nat.div_mul_le_self U (s-1)
    dsimp [g]; rw [Nat.add_mul]; omega
  have twice := Nat.mul_le_mul_left g (show s≤2*(s-1) by omega)
  have size : g*s≤4*U := by nlinarith only [twice,remainder]
  have cap := Nat.mul_le_mul_left (4*q) size
  exact ⟨G,gp,by change 4*q*g*s≤16*q*U; nlinarith only [cap],paid⟩

private theorem two (n : ℕ) : n+1≤2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega
private theorem power (n : ℕ) : ((2:ℕ)^n)^2=4^n := by
  rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; rfl

/-- A positive lower mean forces arbitrarily large genuine near-quadratic
labels whose original endpoints match in any prescribed finite coloring. -/
theorem monochromatic {q : ℕ} (b : ℕ → ℕ) (h : Consistent b) (χ : ℕ → Fin q)
    (m J : ℕ) (means : ∀ n≥J,4^n≤m*value b (4^n)) (L : ℕ) :
    ∃ d≥L, 0<d ∧ χ (b d)=χ (b d+d) ∧ d^2≤(819462144*q^2*m^2+1)*b d*(Nat.log 4 d+1) := by
  classical
  let P := 1042*m^2*(4*q)^2+J+1
  have ppos : J≤P := by dsimp [P]; omega
  have old := CodeEnergy.count_lower b h P m (means P ppos)
  have base : 4*q<count b (P+1) := by
    by_contra! bad
    have cheap := Nat.mul_le_mul_left (1042*m^2*(P+1)) (Nat.pow_le_pow_left bad 2)
    have big := Nat.pow_le_pow_left (two P) 2
    rw [power] at big
    have limit := Nat.mul_lt_mul_of_pos_right (show 1042*m^2*(4*q)^2<P+1 by dsimp [P]; omega)
      (Nat.succ_pos P)
    nlinarith only [old,cheap,big,limit]
  let early := ∑ d∈range L,b d
  obtain ⟨j,late,jump⟩ := QuadraticScale.jumps b h m J means (P+early+1)
  let X := (4:ℕ)^j
  let U := (4:ℕ)^(j+2)
  let A := count b j
  let C := count b (j+2)
  let E := markPrefix b U \ markPrefix b X
  have inc {i z : ℕ} (le : i≤z) : markPrefix b (4^i)⊆markPrefix b (4^z) := by
    intro x hx
    obtain ⟨⟨xp,small⟩,xm⟩ := in_prefix.mp hx
    exact in_prefix.mpr ⟨⟨xp,small.trans (Nat.pow_le_pow_right (by decide) le)⟩,xm⟩
  have ac : count b (P+1)≤A := card_le_card (inc (by omega))
  have card : E.card=C-A := card_sdiff_of_subset (inc (by omega))
  change 2*A<C at jump
  have many : 4*q≤E.card := by omega
  have members (x) (hx : x∈E) : Mark b x ∧ X<x ∧ x≤U := by
    obtain ⟨hi,lo⟩ := mem_sdiff.mp hx
    obtain ⟨⟨xp,small⟩,xm⟩ := in_prefix.mp hi
    exact ⟨xm,by by_contra! small; exact lo (in_prefix.mpr ⟨⟨xp,small⟩,xm⟩),small⟩
  have xpos : 0<X := Nat.pow_pos (by decide)
  obtain ⟨G,_,short,paid⟩ := grid b h χ E U
    (fun x hx => ⟨(members x hx).1,xpos.trans (members x hx).2.1,(members x hx).2.2⟩) many
  have qpos : 0<q := by have := (χ 0).isLt; omega
  obtain ⟨d,hd⟩ := card_pos.mp (show 0<((Icc 1 G).filter (fun d => b d∈E ∧ χ (b d)=χ (b d+d))).card by omega)
  obtain ⟨range,member,color⟩ := mem_filter.mp hd
  have bx := (members (b d) member).2.1
  have enough : L≤d := by
    by_contra! before
    have term : b d≤early := single_le_sum (fun i _ => Nat.zero_le (b i)) (mem_range.mpr before)
    have jx : j≤X := (Nat.le_succ j).trans ((two j).trans (Nat.pow_le_pow_left (by decide) j))
    omega
  have comp := Nat.mul_le_mul (mem_Icc.mp range).2 (show C≤2*E.card by omega)
  have eq : U=16*X := by dsimp [X,U]; rw [pow_add (4:ℕ) j 2]; ring
  rw [eq] at short
  have scale : d*C≤512*q*X := by nlinarith only [comp,short]
  let Q := 1042*m^2*(j+2)
  have raw := CodeEnergy.count_lower b h (j+1) m (means _ (by omega))
  have low : X≤Q*C^2 := (Nat.pow_le_pow_right (n:=4) (by decide) (Nat.le_succ j)).trans raw
  have bound : d^2≤262144*q^2*Q*X := by
    have high := Nat.mul_le_mul_left Q (Nat.pow_le_pow_left scale 2)
    have small := Nat.mul_le_mul_left (d^2) low
    by_contra! bad
    have late := Nat.mul_lt_mul_of_pos_left bad xpos
    nlinarith only [high,small,late]
  let z := Nat.log 4 d+1
  have zp : 0<z := Nat.succ_pos _
  refine ⟨d,enough,(mem_Icc.mp range).1,color,?_⟩
  change d^2≤(819462144*q^2*m^2+1)*b d*z
  by_cases early : 2*z≤j
  · have sh := Nat.lt_pow_succ_log_self (by decide : 1<4) d
    change d<4^z at sh
    have dsq := Nat.pow_lt_pow_left sh (by decide : 2≠0)
    rw [←pow_mul,Nat.mul_comm z 2] at dsq
    have up := (dsq.le.trans (Nat.pow_le_pow_right (by decide) early)).trans bx.le
    have extra := Nat.le_mul_of_pos_right (b d) zp
    have more := Nat.le_mul_of_pos_left (b d*z) (show 0<819462144*q^2*m^2+1 by omega)
    rw [←Nat.mul_assoc] at more
    exact up.trans (extra.trans more)
  · have f := Nat.mul_le_mul (show j+2≤3*z by omega) bx.le
    have joined := Nat.mul_le_mul_left (262144*q^2*1042*m^2) f
    dsimp [Q] at bound
    nlinarith only [joined,bound,Nat.zero_le (b d*z)]

/-- The full small-mean conclusion follows if the near-quadratic envelope
decays just on the multiples of one fixed positive modulus. -/
theorem small_on_multiples (b : ℕ → ℕ) (h : Consistent b) (q : ℕ) (qp : 0<q)
    (decay : ∀ c : ℕ, ∃ L : ℕ, ∀ d≥L, q∣d → c*b d*(Nat.log 4 d+1)<d^2) (m U : ℕ) :
    ∃ N≥U, m*value b N<N := by
  by_contra none
  have horizon (n : ℕ) : n≤4^n := (Nat.le_succ n).trans ((two n).trans (Nat.pow_le_pow_left (by decide) n))
  have lo (n : ℕ) (hn : U≤n) : 4^n≤m*value b (4^n) :=
    Nat.le_of_not_gt (fun bad => none ⟨4^n,hn.trans (horizon n),bad⟩)
  let χ (x : ℕ) : Fin q := ⟨x%q,Nat.mod_lt x qp⟩
  obtain ⟨L,small⟩ := decay (819462144*q^2*m^2+1)
  obtain ⟨d,late,_,same,big⟩ := monochromatic b h χ m U lo L
  have residue : b d+d ≡ b d+0 [MOD q] := by
    simpa only [Nat.ModEq,Nat.add_zero,χ] using (congrArg Fin.val same).symm
  have rest : d ≡ 0 [MOD q] := (Nat.ModEq.refl (b d)).add_left_cancel residue
  exact (Nat.not_lt_of_ge big) (small d late (Nat.modEq_zero_iff_dvd.mp rest))

end Erdos1191.ChromaticThreshold
#print axioms Erdos1191.ChromaticThreshold.grid
#print axioms Erdos1191.ChromaticThreshold.monochromatic
#print axioms Erdos1191.ChromaticThreshold.small_on_multiples
