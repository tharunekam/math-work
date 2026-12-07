module
prelude
public import CubicComparatorTrimming

@[expose] public section
namespace Erdos41.CubicComparatorSeparation
open CubicComparatorPacking

def scales (m s : Nat) : List Nat :=
  match m with
  | 0 => []
  | k+1 => s::scales k (2*s)

theorem length (m s : Nat) : (scales m s).length=m := by
  induction m generalizing s with
  | zero => simp [scales]
  | succ k ih => simp [scales,ih]

private theorem bounds (m s b : Nat) (hb : b∈scales m s) : s≤b ∧ b≤s*2^m := by
  induction m generalizing s with
  | zero => simp [scales] at hb
  | succ n ih =>
    rcases List.mem_cons.mp hb with eq | ht
    · rw [eq]
      have h := Nat.pow_pos (show 0<2 by decide) (n:=n+1)
      have le := Nat.mul_le_mul_left s (show 1≤2^(n+1) by omega)
      simpa only [Nat.mul_one] using And.intro (Nat.le_refl s) le
    · have h := ih (2*s) ht
      have e : 2*s*2^n=s*2^(n+1) := by rw [Nat.pow_succ]; grind
      omega

private theorem separated (m s : Nat) (sp : 0<s) :
    (scales m s).Nodup ∧
    ∀a∈scales m s,∀b∈scales m s,a≠b → 2*a≤b ∨ 2*b≤a := by
  induction m generalizing s with
  | zero => simp [scales]
  | succ n ih =>
    have h := ih (2*s) (by omega)
    constructor
    · refine List.nodup_cons.mpr ⟨?_,h.1⟩
      intro hit
      have v := (bounds n (2*s) s hit).1; omega
    · intro a ha b hb ne
      rcases List.mem_cons.mp ha with ea | rest
      · rcases List.mem_cons.mp hb with eb | bt
        · omega
        · have v := (bounds n (2*s) b bt).1; omega
      · rcases List.mem_cons.mp hb with eb | bt
        · have v := (bounds n (2*s) a rest).1; omega
        · exact h.2 a rest b bt ne

def levels (D : Nat) : Nat := 1200*D+151

/-- Every arbitrary exceptional set for this rational cubic comparator must
pay at least one full model band in squared endpoint-rank capacity. -/
theorem many (f : Nat → Nat) (inc : ∀i j,i<j→f i<f j)
    (unique : ListTripleBridge.Unique (fun a => ∃i,f i=a)) (bad : List Nat)
    (p q D K : Nat) (t : Int) (qp : 0<q) (upper : p≤q*D)
    (kp : 0<K) (large : 150*(2^(levels D)*2^(levels D))≤K)
    (near : ∀i,0<i→i≤5*(K*2^(levels D))→i∉bad→Close f p q t (K^3) i) :
    K^3 ≤ 450*(bad.length*((5*(K*2^(levels D))+1)*(5*(K*2^(levels D))+1))) := by
  let m:=levels D
  let P:=2^m
  let N:=5*(K*P)
  let W:=K^3
  have pair := separated m K kp
  have scaleSize (s : Nat) (hs : s∈scales m K) :
      0<s ∧ 150*(s*s)≤W ∧ W≤s^3 ∧ 5*s≤N := by
    have sb := bounds m K s hs
    change K≤s ∧ s≤K*P at sb
    have sq := Nat.mul_le_mul sb.2 sb.2
    have bound := Nat.mul_le_mul_left 150 sq
    have paid := Nat.mul_le_mul_left (K*K) large
    have e : (K*K)*(150*(P*P))=150*((K*P)*(K*P)) := by grind
    have cube : (K*K)*K=W := by dsimp [W]; grind
    change (K*K)*(150*(P*P))≤(K*K)*K at paid
    have lower := Nat.pow_le_pow_left sb.1 3
    change W≤s^3 at lower
    dsimp only [N]
    omega
  have mult := Nat.mul_le_mul_right W upper
  have c : 4*(p*W)≤q*(4*(D*W)) := by
    have e : (q*D)*W=q*(D*W) := Nat.mul_assoc _ _ _
    have f' : q*(4*(D*W))=4*(q*(D*W)) := by grind
    omega
  have paid := CubicComparatorTrimming.ledger f inc unique (scales m K) bad p q W (4*(D*W)) N t qp c pair.1 pair.2 scaleSize near
  rw [length] at paid
  have left : m*W=1200*(D*W)+151*W := by dsimp [m,levels]; grind
  let Y:=(N+1)*(N+1)
  have right : 150*(2*(4*(D*W))+1+bad.length*(3*Y))=1200*(D*W)+150+450*(bad.length*Y) := by grind
  change m*W≤150*(2*(4*(D*W))+1+bad.length*(3*Y)) at paid
  rw [left,right] at paid
  have positive : 0<W := Nat.pow_pos kp
  change W≤450*(bad.length*Y)
  omega

end Erdos41.CubicComparatorSeparation
#print axioms Erdos41.CubicComparatorSeparation.length
#print axioms Erdos41.CubicComparatorSeparation.many

