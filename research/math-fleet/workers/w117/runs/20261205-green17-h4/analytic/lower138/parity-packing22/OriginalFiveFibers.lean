import Canonical231To84

/-! Exactly one residue class doubles on each parity of a hypothetical ten-red 139-cell interval. -/
namespace Green17FiveFiber
open Green17Prefix204 Green17Tight139

def fiber (g : Nat → Bool) (p k : Nat) :=
  count (fun j => g (p+2*(4*j+k))) 0 17

def OneDouble (a b c d : Nat) : Prop :=
  (a=2 ∧ b=1 ∧ c=1 ∧ d=1) ∨ (a=1 ∧ b=2 ∧ c=1 ∧ d=1) ∨
  (a=1 ∧ b=1 ∧ c=2 ∧ d=1) ∨ (a=1 ∧ b=1 ∧ c=1 ∧ d=2)

theorem positive (f : Nat → Bool) (j n : Nat) (lt : j<n) (bit : f j=true) :
    1≤count f 0 n := by
  have add := count_join f 0 (j+1) (n-(j+1))
  rw [show j+1+(n-(j+1))=n by omega] at add
  have seed : 1≤count f 0 (j+1) := by simp [count,bit]
  omega

theorem four_sum (g : Nat → Bool) (p : Nat) :
    count (fun j=>g (p+2*j)) 0 68 = fiber g p 0+fiber g p 1+fiber g p 2+fiber g p 3 := by
  let h := fun j => g (p+2*j)
  let e := fun j => h (2*j)
  let o := fun j => h (2*j+1)
  have both := parity_count h 34
  change count h 0 68 = count e 0 34 + count o 0 34 at both
  have ev := parity_count e 17
  have od := parity_count o 17
  have eq0 : (fun j => e (2*j)) = (fun j => g (p+2*(4*j+0))) := by
    funext j
    change g _=g _
    congr 1 <;> omega
  have eq1 : (fun j => o (2*j)) = (fun j => g (p+2*(4*j+1))) := by
    funext j
    change g _=g _
    congr 1 <;> omega
  have eq2 : (fun j => e (2*j+1)) = (fun j => g (p+2*(4*j+2))) := by
    funext j
    change g _=g _
    congr 1 <;> omega
  have eq3 : (fun j => o (2*j+1)) = (fun j => g (p+2*(4*j+3))) := by
    funext j
    change g _=g _
    congr 1 <;> omega
  rw [eq0,eq2] at ev
  rw [eq1,eq3] at od
  change count e 0 34 = fiber g p 0+fiber g p 2 at ev
  change count o 0 34 = fiber g p 1+fiber g p 3 at od
  change count h 0 68 = _
  omega

theorem split_five (f : Nat → Bool) (m : Original278 f) (s : Nat) (fits : s+139≤278)
    (cap : count f s 139≤10) :
    count (fun j => f (s+2*j)) 0 68=5 ∧ count (fun j => f ((s+1)+2*j)) 0 68=5 := by
  let g := fun j => f (s+j)
  have holes := empty_half f m s fits cap
  have b136 : g 136=false := holes 136 (by simp [Borders]) 0 (by decide)
  have b137 : g 137=false := holes 136 (by simp [Borders]) 1 (by decide)
  have b138 : g 138=false := holes 136 (by simp [Borders]) 2 (by decide)
  have w0 := Green17Long69.original_five f m s (by omega)
  have w1 := Green17Long69.original_five f m (s+1) (by omega)
  let e := fun j => g (2*j)
  let o := fun j => g (2*j+1)
  have e69 : 5≤count e 0 69 := w0
  have ofn : (fun j => f ((s+1)+2*j)) = o := by
    funext j
    change f _=f _
    congr 1 <;> omega
  rw [ofn] at w1 ⊢
  change count e 0 68=5 ∧ count o 0 68=5
  have joined := parity_count g 69
  change count g 0 138=count e 0 69+count o 0 69 at joined
  have small : count g 0 139≤10 := by simpa [g,translated_count] using cap
  have last : count g 0 139=count g 0 138 := by
    change count g 0 138+(if g 138 then 1 else 0)=_
    simp [b138]
  have ec : count e 0 69=count e 0 68 := by
    change count e 0 68+(if g 136 then 1 else 0)=_
    simp [b136]
  have oc : count o 0 69=count o 0 68 := by
    change count o 0 68+(if g 137 then 1 else 0)=_
    simp [b137]
  omega

theorem residue_profile (f : Nat → Bool) (m : Original278 f) (s p : Nat) (fits : s+139≤278)
    (par : p<2) (cap : count f s 139≤10) :
    let g := fun j => f (s+j)
    OneDouble (fiber g p 0) (fiber g p 1) (fiber g p 2) (fiber g p 3) := by
  let g := fun j => f (s+j)
  change OneDouble (fiber g p 0) (fiber g p 1) (fiber g p 2) (fiber g p 3)
  have halves := split_five f m s fits cap
  have source : count (fun j => g (p+2*j)) 0 68=5 := by
    rcases (show p=0 ∨ p=1 by omega) with h|h <;> subst p
    · simpa [g] using halves.1
    · simpa [g,Nat.add_assoc] using halves.2
  have each (k : Nat) (hk : k<4) : 1≤fiber g p k := by
    obtain ⟨j,hj,bit⟩ := m.hit (s+p+2*k) 8 (by decide) (by omega)
    apply positive (fun t => g (p+2*(4*t+k))) j 17 hj
    change f _=true
    rw [show s+(p+2*(4*j+k))=s+p+2*k+j*8 by omega]
    exact bit
  have sum := four_sum g p
  have c0 := each 0 (by decide)
  have c1 := each 1 (by decide)
  have c2 := each 2 (by decide)
  have c3 := each 3 (by decide)
  unfold OneDouble
  omega

theorem original_profile (r : Fin 278 → Bool) (hr : Green17Dyadic.RedFree r)
    (hb : Green17Dyadic.BlueFree r) (s p : Nat) (fits : s+139≤278) (par : p<2)
    (cap : count (Green17Dyadic.extend139 r) s 139≤10) :
    let g := fun j => Green17Dyadic.extend139 r (s+j)
    OneDouble (fiber g p 0) (fiber g p 1) (fiber g p 2) (fiber g p 3) :=
  residue_profile _ (Green17Dyadic.original139 r hr hb) s p fits par cap

#print axioms split_five
#print axioms residue_profile
#print axioms original_profile
end Green17FiveFiber
