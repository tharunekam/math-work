module
public import NearDifference
@[expose] public section

namespace A154258.ParityGapReduction
open ShiftDifference

/-- The ordered parity bits of the two Fibonacci values. -/
def Sig (s t : Nat) : Nat × Nat := (Nat.fib s%2,Nat.fib t%2)

private def rep (i : Nat) : Nat := if Nat.fib i%2=0 then 3 else 2

private theorem representative (i : Nat) :
    2≤rep i ∧ rep i≤3 ∧ Nat.fib (rep i)%2=Nat.fib i%2 := by
  by_cases h : Nat.fib i%2=0
  · simpa only [rep, if_pos h,h] using (show 2≤3 ∧ 3≤3 ∧ Nat.fib 3%2=0 by decide)
  · have hp : Nat.fib i%2=1 := by omega
    simpa only [rep,if_neg h,hp] using (show 2≤2 ∧ 2≤3 ∧ Nat.fib 2%2=1 by decide)

private theorem switch_eligible {s t x y : Nat} (h : Eligible s t)
    (hx : 2≤x) (hy : 2≤y) (a : Nat.fib x%2=Nat.fib s%2)
    (b : Nat.fib y%2=Nat.fib t%2) : Eligible x y := by
  refine ⟨hx,hy,?_⟩
  simpa only [Nat.odd_iff,a,b] using h.2.2

private theorem linear_limit (K H x y : Nat) (hK : 6≤K)
    (hH : H<Nat.fib (K-3)) (hy : 2≤y) (hxy : x<y)
    (hg : Nat.fib y≤Nat.fib x+Nat.fib K^2+H) : y≤2*K := by
  have hf : Nat.fib (2*K-1)=Nat.fib K^2+Nat.fib (K-1)^2 := by
    obtain ⟨j,hj⟩ : ∃ j, K=j+1 := ⟨K-1,by omega⟩
    have hh := Nat.fib_two_mul_add_one j
    rw [show 2*j+1=2*K-1 by omega,show j+1=K by omega,show j=K-1 by omega] at hh
    exact hh
  have hpos : 0<Nat.fib (K-1) := Nat.fib_pos.mpr (by omega)
  have hm := Nat.fib_mono (show K-3≤K-1 by omega)
  have hsq : Nat.fib (K-1) ≤ Nat.fib (K-1)^2 := by
    rw [pow_two]
    simpa using Nat.mul_le_mul_left (Nat.fib (K-1)) (show 1 ≤ Nat.fib (K-1) by omega)
  by_contra! h
  obtain ⟨j,hj⟩ : ∃ j, y=j+2 := ⟨y-2,by omega⟩
  have hy' : Nat.fib y=Nat.fib j+Nat.fib (j+1) := by rw [hj,Nat.fib_add_two]
  have m1 := Nat.fib_mono (show x≤j+1 by omega)
  have m2 := Nat.fib_mono (show 2*K-1≤j by omega)
  omega


private theorem small (K H d s t b u : Nat)
    (hK : 6≤K) (hH : H<Nat.fib (K-3)) (hdH : d≤H)
    (hs : Eligible s t) (hb : Eligible b u) (ht : t≤K) (hu : u≤K)
    (eq : shift s t+d=shift b u) :
    ∃ x y z w, InRect K x y ∧ InRect K z w ∧
      Sig x y=Sig s t ∧ Sig z w=Sig b u ∧ shift x y+d=shift z w := by
  by_cases h : s=b
  · subst b
    obtain ⟨lo,hi,color⟩ := representative s
    exact ⟨rep s,t,rep s,u,
      ⟨switch_eligible hs lo hs.2.1 color rfl,by omega,ht⟩,
      ⟨switch_eligible hb lo hb.2.1 color rfl,by omega,hu⟩,
      by simp only [Sig,color],by simp only [Sig,color],
      by unfold shift at *; omega⟩
  have mt : Nat.fib t^2≤Nat.fib K^2 := Nat.pow_le_pow_left (Nat.fib_mono ht) 2
  have mu : Nat.fib u^2≤Nat.fib K^2 := Nat.pow_le_pow_left (Nat.fib_mono hu) 2
  have lin1 : Nat.fib s≤Nat.fib b+Nat.fib K^2+H := by unfold shift at eq; omega
  have lin2 : Nat.fib b≤Nat.fib s+Nat.fib K^2+H := by unfold shift at eq; omega
  have caps : s≤2*K ∧ b≤2*K := by
    rcases lt_or_gt_of_ne h with h|h
    · have m := linear_limit K H s b hK hH hb.1 h lin2
      omega
    · have m := linear_limit K H b s hK hH hs.1 h lin1
      omega
  exact ⟨s,t,b,u,⟨hs,caps.1,ht⟩,⟨hb,caps.2,hu⟩,rfl,rfl,eq⟩

private theorem outside_impossible (K H d s t b u : Nat)
    (hK : 6≤K) (hH : H<Nat.fib (K-3)) (hd : 0<d) (hdH : d≤H)
    (nonfib : ∀ j, d≠Nat.fib j)
    (hs : Eligible s t) (hb : Eligible b u) (ht : K<t) (hut : u<t)
    (hg : Gap d (shift s t) (shift b u)) : False := by
  obtain ⟨i,hi⟩ : ∃ i, t=i+6 := ⟨t-6,by omega⟩
  subst t
  have hsmall : H<Nat.fib (i+2) :=
    lt_of_lt_of_le hH (Nat.fib_mono (by omega : K-3≤i+2))
  have h1 : Nat.fib s+Nat.fib (i+6)^2<Nat.fib b+Nat.fib u^2+Nat.fib (i+2) := by
    unfold Gap shift at hg
    rcases hg with h|h <;> omega
  have h2 : Nat.fib b+Nat.fib u^2<Nat.fib s+Nat.fib (i+6)^2+Nat.fib (i+2) := by
    unfold Gap shift at hg
    rcases hg with h|h <;> omega
  have hnear := near_large i s u b (by omega) hs.1 hb.2.1 hb.1 hut h1 h2
  apply nonfib s
  unfold Gap shift at hg
  rcases hg with h|h <;> rcases hnear with hn|hn <;> omega

/-- For every positive non-Fibonacci distance, the finite reduction preserves
the exact ordered pair of Fibonacci parities at both endpoints. -/
theorem reduce (K H d s t b u : Nat) (hK : 6≤K) (hH : H<Nat.fib (K-3))
    (hd : 0<d) (hdH : d≤H) (nonfib : ∀ j, d≠Nat.fib j)
    (hs : Eligible s t) (hb : Eligible b u) (eq : shift s t+d=shift b u) :
    ∃ x y z w, InRect K x y ∧ InRect K z w ∧
      Sig x y=Sig s t ∧ Sig z w=Sig b u ∧ shift x y+d=shift z w := by
  by_cases htu : t=u
  · subst u
    obtain ⟨lo,hi,col⟩ := representative t
    have h1 := switch_eligible hs hs.1 lo rfl col
    have h2 := switch_eligible hb hb.1 lo rfl col
    have e : shift s (rep t)+d=shift b (rep t) := by unfold shift at *; omega
    obtain ⟨x,y,z,w,hx,hz,sa,sb,gg⟩ :=
      small K H d s (rep t) b (rep t) hK hH hdH h1 h2 (by omega) (by omega) e
    exact ⟨x,y,z,w,hx,hz,by simpa only [Sig,col] using sa,
      by simpa only [Sig,col] using sb,gg⟩
  by_cases ht : t≤K
  · by_cases hu : u≤K
    · exact small K H d s t b u hK hH hdH hs hb ht hu eq
    · exact False.elim (outside_impossible K H d b u s t hK hH hd hdH nonfib hb hs
        (by omega) (by omega) (Or.inr eq))
  · rcases lt_or_gt_of_ne htu with h|h
    · exact False.elim (outside_impossible K H d b u s t hK hH hd hdH nonfib hb hs
        (by omega) h (Or.inr eq))
    · exact False.elim (outside_impossible K H d s t b u hK hH hd hdH nonfib hs hb
        (by omega) h (Or.inl eq))

#print axioms reduce
end A154258.ParityGapReduction
