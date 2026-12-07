import DigitProgram
namespace Erdos28.DigitProgram

private theorem digitBound {B d e K : Nat} (hd : d < B) (he : e < K) :
    d + B*e < B*K := by
  have h := Nat.mul_le_mul_left B (show e+1 ≤ K by omega)
  rw [Nat.mul_succ] at h
  omega

private theorem runRange {B W : Nat} (p : Program) (h : valid B p) {i x : Nat}
    (hx : runs B W p i x) : x < B^(layers p + 1) := by
  induction p generalizing i x with
  | last f => simpa [layers] using (h i).2 x hx
  | step f p ih =>
    obtain ⟨j,_,d,hd,y,hy,rfl⟩ := hx
    have limit := digitBound ((h.1 _ _).2 _ hd) (ih h.2 hy)
    simpa only [layers, Nat.pow_succ'] using limit

private def Segment (B W k : Nat) (p tail : Program) (P : Nat → Nat → Nat → Prop) :=
  (∀ i j v, P i j v → v < B^k ∧ (j < W ∨ (k=0 ∧ i=j))) ∧
  ∀ i x, runs B W p i x ↔ ∃ j d y, P i j d ∧ runs B W tail j y ∧ x=d+B^k*y

private theorem splitPrefix {B W : Nat} (k l : Nat) (p : Program) (hp : valid B p)
    (depth : layers p = k+l) :
    ∃ tail, layers tail = l ∧ valid B tail ∧ ∃ P, Segment B W k p tail P := by
  induction k generalizing p with
  | zero =>
    refine ⟨p, by simpa using depth, hp, fun i j d => i=j ∧ d=0, ?_, ?_⟩
    · rintro i j v ⟨rfl,rfl⟩
      exact ⟨by simp, Or.inr ⟨rfl,rfl⟩⟩
    · intro i x
      constructor
      · intro hx
        exact ⟨i,0,x,⟨rfl,rfl⟩,hx,by simp⟩
      · rintro ⟨j,d,y,⟨rfl,rfl⟩,hy,rfl⟩
        simpa using hy
  | succ k ih =>
    cases p with
    | last f => simp only [layers] at depth; omega
    | step f t =>
      have ht : layers t = k+l := by simp only [layers] at depth; omega
      obtain ⟨tail,dl,good,P,bounds,split⟩ := ih t hp.2 ht
      let Q (i j v : Nat) := ∃ mid < W, ∃ d ∈ f i mid, ∃ e, P mid j e ∧ v=d+B*e
      refine ⟨tail,dl,good,Q,?_,?_⟩
      · rintro i j v ⟨mid,hm,d,hd,e,heq,rfl⟩
        obtain ⟨he,hj⟩ := bounds _ _ _ heq
        refine ⟨?_,Or.inl ?_⟩
        · simpa only [Nat.pow_succ'] using digitBound ((hp.1 _ _).2 _ hd) he
        · rcases hj with hj | ⟨_,rfl⟩
          · exact hj
          · exact hm
      · intro i x
        constructor
        · rintro ⟨mid,hm,d,hd,z,hz,rfl⟩
          obtain ⟨j,e,y,heq,hy,rfl⟩ := (split _ _).1 hz
          refine ⟨j,d+B*e,y,⟨mid,hm,d,hd,e,heq,rfl⟩,hy,?_⟩
          simp only [Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        · rintro ⟨j,v,y,⟨mid,hm,d,hd,e,heq,rfl⟩,hy,rfl⟩
          refine ⟨mid,hm,d,hd,e+B^k*y,(split _ _).2 ⟨j,e,y,heq,hy,rfl⟩,?_⟩
          simp only [Nat.pow_succ', Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private noncomputable def radixList (Q : Nat) (P : Nat → Prop) : List Nat := by
  classical
  exact (List.range Q).filter fun x => decide (P x)
private theorem goodRadix (Q : Nat) (P : Nat → Prop) : Good Q (radixList Q P) := by
  classical
  refine ⟨(List.nodup_range (n:=Q)).filter _,?_⟩
  intro d hd
  exact List.mem_range.mp (List.mem_filter.mp hd).1
private theorem memRadix (Q : Nat) (P : Nat → Prop) (x : Nat) :
    x ∈ radixList Q P ↔ x<Q ∧ P x := by classical simp [radixList]

/-- Grouping equal numbers of consecutive low-to-high digits preserves all
accepting runs, even with layer-dependent, nondeterministic transition lists.
The set of allowed group values is deduplicated by filtering the whole radix. -/
theorem coarsen {B W k : Nat} (_hB : 0 < B) (hk : 0 < k) (r : Nat) (p : Program)
    (hp : valid B p) (len : layers p + 1 = k * (r+1)) :
    ∃ q : Program, layers q = r ∧ valid (B^k) q ∧
      ∀ i x, runs (B^k) W q i x ↔ runs B W p i x := by
  induction r generalizing p with
  | zero =>
    have dk : layers p + 1 = k := by simpa using len
    refine ⟨.last (fun i => radixList (B^k) (runs B W p i)),rfl,fun _ => goodRadix _ _,?_⟩
    intro i x
    change x ∈ radixList (B^k) (runs B W p i) ↔ _
    rw [memRadix]
    refine ⟨And.right,fun hx => ⟨?_,hx⟩⟩
    rw [← dk]
    exact runRange p hp hx
  | succ r ih =>
    let l := k*(r+1)-1
    have e : layers p = k+l := by
      dsimp [l]
      rw [Nat.mul_succ] at len
      have pos := Nat.mul_pos hk (show 0 < r+1 by omega)
      omega
    obtain ⟨t,ht,hv,P,bounds,split⟩ := splitPrefix (W:=W) k l p hp e
    have tl : layers t + 1 = k*(r+1) := by
      rw [ht]
      dsimp [l]
      have pos := Nat.mul_pos hk (show 0<r+1 by omega)
      omega
    obtain ⟨tail,hl,hgood,eq⟩ := ih t hv tl
    let f i j := radixList (B^k) (P i j)
    refine ⟨.step f tail,by simp [layers,hl],⟨fun _ _ => goodRadix _ _,hgood⟩,?_⟩
    intro i x
    constructor
    · rintro ⟨j,_,d,hd,y,hy,hx⟩
      exact (split _ _).2 ⟨j,d,y,((memRadix _ _ _).1 hd).2,(eq _ _).1 hy,hx⟩
    · intro h
      obtain ⟨j,d,y,heq,hy,hx⟩ := (split _ _).1 h
      obtain ⟨hd,hj⟩ := bounds _ _ _ heq
      refine ⟨j,?_,d,(memRadix _ _ _).2 ⟨hd,heq⟩,y,(eq _ _).2 hy,hx⟩
      rcases hj with hlt | ⟨zero,_⟩
      · exact hlt
      · omega
#print axioms coarsen
end Erdos28.DigitProgram
