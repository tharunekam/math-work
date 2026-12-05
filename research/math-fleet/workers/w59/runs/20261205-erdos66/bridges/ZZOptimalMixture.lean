import PackedMixtureDonors

/-! Sharp minimum mass of integer mixing weights for the nine explicit donors.
All row counts use the registered ordered representation function. -/

open AdditiveCombinatorics

namespace Erdos66Certificates.Mixture4383

structure Weights where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ
  g : ℕ
  h : ℕ
  i : ℕ

def mass (w : Weights) : ℕ :=
  w.a + w.b + w.c + w.d + w.e + w.f + w.g + w.h + w.i

def actual (w : Weights) (n : ℕ) : ℕ :=
  w.a * sumRep (donorA.support : Set ℕ) n +
    w.b * sumRep (donorB.support : Set ℕ) n +
    w.c * sumRep (donorC.support : Set ℕ) n +
    w.d * sumRep (donorD.support : Set ℕ) n +
    w.e * sumRep (donorE.support : Set ℕ) n +
    w.f * sumRep (donorF.support : Set ℕ) n +
    w.g * sumRep (donorG.support : Set ℕ) n +
    w.h * sumRep (donorH.support : Set ℕ) n +
    w.i * sumRep (donorI.support : Set ℕ) n

private def packedTotal (w : Weights) (n : ℕ) : ℕ :=
  w.a * readRow donorA n +
    w.b * readRow donorB n +
    w.c * readRow donorC n +
    w.d * readRow donorD n +
    w.e * readRow donorE n +
    w.f * readRow donorF n +
    w.g * readRow donorG n +
    w.h * readRow donorH n +
    w.i * readRow donorI n

private theorem packed_eq (w : Weights) (n : ℕ) : packedTotal w n = actual w n := by
  simp only [packedTotal, actual, readRow_eq]

def lowerBand (n : ℕ) : ℕ :=
  let k := (n+1).log2
  2*(k-(Nat.sqrt (k-1)+1))

def upperBand (n : ℕ) : ℕ :=
  let k := (n+1).log2
  2*(k+(Nat.sqrt (k-1)+1))

def Feasible (w : Weights) : Prop :=
  ∀ n : ℕ, 64 ≤ n → n < 4383 →
    lowerBand n * mass w ≤ actual w n ∧ actual w n ≤ upperBand n * mass w

def optimal : Weights := ⟨2,1,0,1,2,1,1,4,0⟩

private abbrev packedBand (n : ℕ) : Prop :=
  lowerBand n * 12 ≤ packedTotal optimal n ∧ packedTotal optimal n ≤ upperBand n * 12

private theorem optimal_mass : mass optimal = 12 := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem all_blocks : ∀ a : Fin 9, ∀ b : Fin 8, ∀ i : Fin 64,
    let n := 64 + 512*a.val + 64*b.val + i.val
    n < 4383 → packedBand n := by decide +kernel

theorem optimal_feasible : Feasible optimal := by
  intro n hl hu
  let a : Fin 9 := ⟨(n-64)/512,by omega⟩
  let b : Fin 8 := ⟨((n-64)%512)/64,by omega⟩
  let i : Fin 64 := ⟨((n-64)%64),by omega⟩
  have he : 64+512*a.val+64*b.val+i.val=n := by dsimp [a,b,i]; omega
  have h : 64+512*a.val+64*b.val+i.val < 4383 →
      packedBand (64+512*a.val+64*b.val+i.val) := all_blocks a b i
  rw [he] at h
  rw [optimal_mass, ← packed_eq]
  exact h hu

private theorem row3933 (w : Weights) (hw : Feasible w) : w.f ≤ w.g := by
  have h := hw 3933 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 3933 = 30 ∧
      readRow donorB 3933 = 30 ∧
      readRow donorC 3933 = 30 ∧
      readRow donorD 3933 = 30 ∧
      readRow donorE 3933 = 30 ∧
      readRow donorF 3933 = 32 ∧
      readRow donorG 3933 = 28 ∧
      readRow donorH 3933 = 30 ∧
      readRow donorI 3933 = 30 ∧
      lowerBand 3933 = 14 ∧
      upperBand 3933 = 30 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4025 (w : Weights) (hw : Feasible w) : w.i ≤ w.c+w.f := by
  have h := hw 4025 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4025 = 14 ∧
      readRow donorB 4025 = 14 ∧
      readRow donorC 4025 = 16 ∧
      readRow donorD 4025 = 14 ∧
      readRow donorE 4025 = 14 ∧
      readRow donorF 4025 = 16 ∧
      readRow donorG 4025 = 14 ∧
      readRow donorH 4025 = 14 ∧
      readRow donorI 4025 = 12 ∧
      lowerBand 4025 = 14 ∧
      upperBand 4025 = 30 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4029 (w : Weights) (hw : Feasible w) : w.c ≤ w.g := by
  have h := hw 4029 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4029 = 14 ∧
      readRow donorB 4029 = 14 ∧
      readRow donorC 4029 = 12 ∧
      readRow donorD 4029 = 14 ∧
      readRow donorE 4029 = 14 ∧
      readRow donorF 4029 = 14 ∧
      readRow donorG 4029 = 16 ∧
      readRow donorH 4029 = 14 ∧
      readRow donorI 4029 = 14 ∧
      lowerBand 4029 = 14 ∧
      upperBand 4029 = 30 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4071 (w : Weights) (hw : Feasible w) : w.e ≤ w.b+w.c+w.f := by
  have h := hw 4071 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4071 = 14 ∧
      readRow donorB 4071 = 16 ∧
      readRow donorC 4071 = 16 ∧
      readRow donorD 4071 = 14 ∧
      readRow donorE 4071 = 12 ∧
      readRow donorF 4071 = 16 ∧
      readRow donorG 4071 = 14 ∧
      readRow donorH 4071 = 14 ∧
      readRow donorI 4071 = 14 ∧
      lowerBand 4071 = 14 ∧
      upperBand 4071 = 30 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4115 (w : Weights) (hw : Feasible w) : w.g ≤ w.d := by
  have h := hw 4115 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4115 = 16 ∧
      readRow donorB 4115 = 16 ∧
      readRow donorC 4115 = 16 ∧
      readRow donorD 4115 = 18 ∧
      readRow donorE 4115 = 16 ∧
      readRow donorF 4115 = 16 ∧
      readRow donorG 4115 = 14 ∧
      readRow donorH 4115 = 16 ∧
      readRow donorI 4115 = 16 ∧
      lowerBand 4115 = 16 ∧
      upperBand 4115 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4157 (w : Weights) (hw : Feasible w) : w.a ≤ w.f+w.g := by
  have h := hw 4157 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4157 = 34 ∧
      readRow donorB 4157 = 32 ∧
      readRow donorC 4157 = 32 ∧
      readRow donorD 4157 = 32 ∧
      readRow donorE 4157 = 32 ∧
      readRow donorF 4157 = 30 ∧
      readRow donorG 4157 = 30 ∧
      readRow donorH 4157 = 32 ∧
      readRow donorI 4157 = 32 ∧
      lowerBand 4157 = 16 ∧
      upperBand 4157 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4164 (w : Weights) (hw : Feasible w) : w.i ≤ w.h := by
  have h := hw 4164 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4164 = 32 ∧
      readRow donorB 4164 = 32 ∧
      readRow donorC 4164 = 32 ∧
      readRow donorD 4164 = 32 ∧
      readRow donorE 4164 = 32 ∧
      readRow donorF 4164 = 32 ∧
      readRow donorG 4164 = 32 ∧
      readRow donorH 4164 = 30 ∧
      readRow donorI 4164 = 34 ∧
      lowerBand 4164 = 16 ∧
      upperBand 4164 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4246 (w : Weights) (hw : Feasible w) : w.b ≤ w.g := by
  have h := hw 4246 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4246 = 16 ∧
      readRow donorB 4246 = 14 ∧
      readRow donorC 4246 = 16 ∧
      readRow donorD 4246 = 16 ∧
      readRow donorE 4246 = 16 ∧
      readRow donorF 4246 = 16 ∧
      readRow donorG 4246 = 18 ∧
      readRow donorH 4246 = 16 ∧
      readRow donorI 4246 = 16 ∧
      lowerBand 4246 = 16 ∧
      upperBand 4246 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4282 (w : Weights) (hw : Feasible w) : w.c ≤ w.b := by
  have h := hw 4282 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4282 = 32 ∧
      readRow donorB 4282 = 30 ∧
      readRow donorC 4282 = 34 ∧
      readRow donorD 4282 = 32 ∧
      readRow donorE 4282 = 32 ∧
      readRow donorF 4282 = 32 ∧
      readRow donorG 4282 = 32 ∧
      readRow donorH 4282 = 32 ∧
      readRow donorI 4282 = 32 ∧
      lowerBand 4282 = 16 ∧
      upperBand 4282 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4352 (w : Weights) (hw : Feasible w) : w.h ≤ w.b+w.c+2*w.d+w.e+2*w.f := by
  have h := hw 4352 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4352 = 16 ∧
      readRow donorB 4352 = 18 ∧
      readRow donorC 4352 = 18 ∧
      readRow donorD 4352 = 20 ∧
      readRow donorE 4352 = 18 ∧
      readRow donorF 4352 = 20 ∧
      readRow donorG 4352 = 16 ∧
      readRow donorH 4352 = 14 ∧
      readRow donorI 4352 = 16 ∧
      lowerBand 4352 = 16 ∧
      upperBand 4352 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4377 (w : Weights) (hw : Feasible w) : 4*w.d ≤ w.a+w.e := by
  have h := hw 4377 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4377 = 30 ∧
      readRow donorB 4377 = 32 ∧
      readRow donorC 4377 = 32 ∧
      readRow donorD 4377 = 40 ∧
      readRow donorE 4377 = 30 ∧
      readRow donorF 4377 = 32 ∧
      readRow donorG 4377 = 32 ∧
      readRow donorH 4377 = 32 ∧
      readRow donorI 4377 = 32 ∧
      lowerBand 4377 = 16 ∧
      upperBand 4377 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private theorem row4382 (w : Weights) (hw : Feasible w) : w.a+3*w.b+3*w.c+3*w.d ≤ 2*w.h+w.i := by
  have h := hw 4382 (by decide) (by decide)
  rw [← packed_eq] at h
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi,hl,hu⟩ :
      readRow donorA 4382 = 34 ∧
      readRow donorB 4382 = 38 ∧
      readRow donorC 4382 = 38 ∧
      readRow donorD 4382 = 38 ∧
      readRow donorE 4382 = 32 ∧
      readRow donorF 4382 = 32 ∧
      readRow donorG 4382 = 32 ∧
      readRow donorH 4382 = 28 ∧
      readRow donorI 4382 = 30 ∧
      lowerBand 4382 = 16 ∧
      upperBand 4382 = 32 := by decide +kernel
  simp only [mass, packedTotal, ha, hb, hc, hd, he, hf, hg, hh, hi, hl, hu] at h
  omega

private structure Necessary (w : Weights) : Prop where
  r3933 : w.f ≤ w.g
  r4025 : w.i ≤ w.c+w.f
  r4029 : w.c ≤ w.g
  r4071 : w.e ≤ w.b+w.c+w.f
  r4115 : w.g ≤ w.d
  r4157 : w.a ≤ w.f+w.g
  r4164 : w.i ≤ w.h
  r4246 : w.b ≤ w.g
  r4282 : w.c ≤ w.b
  r4352 : w.h ≤ w.b+w.c+2*w.d+w.e+2*w.f
  r4377 : 4*w.d ≤ w.a+w.e
  r4382 : w.a+3*w.b+3*w.c+3*w.d ≤ 2*w.h+w.i

private theorem necessary (w : Weights) (hw : Feasible w) : Necessary w :=
  ⟨row3933 w hw,
   row4025 w hw,
   row4029 w hw,
   row4071 w hw,
   row4115 w hw,
   row4157 w hw,
   row4164 w hw,
   row4246 w hw,
   row4282 w hw,
   row4352 w hw,
   row4377 w hw,
   row4382 w hw⟩

private theorem bounds (w : Weights) (hn : Necessary w) (hm : 0 < mass w) :
    0 < w.g ∧ w.g ≤ w.a ∧ w.g ≤ 2*w.b ∧ w.g ≤ w.d ∧
    2*w.g ≤ w.e ∧ w.g ≤ 2*w.f ∧ 0 < w.h := by
  rcases hn with ⟨r3933,r4025,r4029,r4071,r4115,r4157,r4164,r4246,r4282,r4352,r4377,r4382⟩
  unfold mass at hm
  have hg : 0 < w.g := by omega
  exact ⟨hg, by omega, by omega, by omega, by omega, by omega, by omega⟩

theorem seven_positive (w : Weights) (hw : Feasible w) (hm : 0 < mass w) :
    0 < w.a ∧ 0 < w.b ∧ 0 < w.d ∧ 0 < w.e ∧ 0 < w.f ∧ 0 < w.g ∧ 0 < w.h := by
  obtain ⟨hg,ha,hb,hd,he,hf,hh⟩ := bounds w (necessary w hw) hm
  exact ⟨by omega, by omega, by omega, by omega, by omega, hg, hh⟩

private theorem small_mass_fields (w : Weights) (hw : Feasible w)
    (hm : 0 < mass w) (hsmall : mass w ≤ 12) :
    w.a=2 ∧ w.b=1 ∧ w.c=0 ∧ w.d=1 ∧ w.e=2 ∧ w.f=1 ∧ w.g=1 ∧ w.h=4 ∧ w.i=0 := by
  have hn := necessary w hw
  obtain ⟨hg,ha,hb,hd,he,hf,hh⟩ := bounds w hn hm
  rcases hn with ⟨r3933,r4025,r4029,r4071,r4115,r4157,r4164,r4246,r4282,r4352,r4377,r4382⟩
  unfold mass at hsmall
  have hg1 : w.g=1 := by omega
  have hb1 : w.b=1 := by omega
  have hf1 : w.f=1 := by omega
  have hd1 : w.d=1 := by omega
  have hc0 : w.c=0 := by omega
  exact ⟨by omega, hb1, hc0, hd1, by omega, hf1, hg1, by omega, by omega⟩

theorem minimum_mass (w : Weights) (hw : Feasible w) (hm : 0 < mass w) : 12 ≤ mass w := by
  by_contra! hsmall
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := small_mass_fields w hw hm (by omega)
  unfold mass at hsmall
  omega

theorem unique_at_minimum (w : Weights) (hw : Feasible w) (hm : mass w=12) : w=optimal := by
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh,hi⟩ := small_mass_fields w hw (by omega) (by omega)
  cases w with
  | mk a b c d e f g h i =>
    change a = 2 at ha
    change b = 1 at hb
    change c = 0 at hc
    change d = 1 at hd
    change e = 2 at he
    change f = 1 at hf
    change g = 1 at hg
    change h = 4 at hh
    change i = 0 at hi
    subst a
    subst b
    subst c
    subst d
    subst e
    subst f
    subst g
    subst h
    subst i
    rfl

end Erdos66Certificates.Mixture4383

#print axioms Erdos66Certificates.Mixture4383.optimal_feasible
#print axioms Erdos66Certificates.Mixture4383.seven_positive
#print axioms Erdos66Certificates.Mixture4383.minimum_mass
#print axioms Erdos66Certificates.Mixture4383.unique_at_minimum
