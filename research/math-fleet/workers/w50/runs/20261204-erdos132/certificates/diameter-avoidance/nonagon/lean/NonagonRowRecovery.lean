import Mathlib
import NonagonOrbitData

namespace Erdos132.NonagonGram

def advance (i : Site) (k : Nat) : Site := Fin.ofNat 9 (i.val+k)

def encode (f : Site → Fin 4) : Nat := (f 0).val+4*((f 1).val+4*((f 2).val+4*((f 3).val+4*((f 4).val+4*((f 5).val+4*((f 6).val+4*((f 7).val+4*((f 8).val))))))))

private theorem encode_lt (f : Site → Fin 4) : encode f<262144 := by
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  have h4 := (f 4).isLt
  have h5 := (f 5).isLt
  have h6 := (f 6).isLt
  have h7 := (f 7).isLt
  have h8 := (f 8).isLt
  unfold encode
  omega

private theorem get_digit (f : Site → Fin 4) (i : Site) :
    (encode f/4^i.val)%4=(f i).val := by
  have h0 := (f 0).isLt
  have h1 := (f 1).isLt
  have h2 := (f 2).isLt
  have h3 := (f 3).isLt
  have h4 := (f 4).isLt
  have h5 := (f 5).isLt
  have h6 := (f 6).isLt
  have h7 := (f 7).isLt
  have h8 := (f 8).isLt
  fin_cases i <;> norm_num [encode] <;> omega

private theorem forward_level (f : Site → Fin 4) (i : Site) (k : Fin 4) :
    level (encode f) i (advance i (k.val+1)) =
      if k.val=3 then 5 else k.val+1+(if (f i).val<k.val+1 then 1 else 0) := by
  have offset : ∀ (s : Site) (t : Fin 4), ((advance s (t.val+1)).val+9-s.val)%9=t.val+1 := by
    decide +kernel
  simp only [level,offset]
  have le : k.val+1≤4 := by omega
  have low : k.val+1≤9-(k.val+1) := by omega
  rw [if_pos le,min_eq_left low,get_digit]
  fin_cases k <;> simp

private theorem diagonal_level (c : Nat) (i : Site) : level c i i=0 := by
  have offset : (i.val+9-i.val)%9=0 := by omega
  simp [level,offset]

private theorem swap_level (c : Nat) (i j : Site) : level c i j=level c j i := by
  fin_cases i <;> fin_cases j <;> norm_num [level]

private theorem constant_omits : ∀ z : Fin 4,∃ k : Gap,∀ i j : Site,
    level (87381*z.val) i j≠k.val+1 := by decide +kernel

/-- Recover the omission of the single skipped short rank from a strictly
increasing triple in {1,2,3,4}. -/
private theorem row_code (a b c : Nat) (lo : 0<a) (ab : a<b) (bc : b<c) (hi : c<5) :
    ∃ z : Fin 4, a=1+(if z.val<1 then 1 else 0) ∧
      b=2+(if z.val<2 then 1 else 0) ∧ c=3+(if z.val<3 then 1 else 0) := by
  by_cases first : a=2
  · exact ⟨0,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  by_cases second : b=3
  · exact ⟨1,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  by_cases third : c=4
  · exact ⟨2,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩
  exact ⟨3,by norm_num; omega,by norm_num; omega,by norm_num; omega⟩

theorem recover_rows (rank : Site → Site → Nat) (diag : ∀ i,rank i i=0)
    (symm : ∀ i j,rank i j=rank j i)
    (forward : ∀ i,0<rank i (advance i 1) ∧ rank i (advance i 1)<rank i (advance i 2) ∧
      rank i (advance i 2)<rank i (advance i 3) ∧ rank i (advance i 3)<5 ∧ rank i (advance i 4)=5)
    (back : ∀ i,rank i (reverseSite i 1)<rank i (reverseSite i 2) ∧
      rank i (reverseSite i 2)<rank i (reverseSite i 3))
    (all : ∀ k : Gap,∃ i j,rank i j=k.val+1) :
    ∃ c : Nat,c<262144 ∧ admissible c=true ∧ ∀ i j,rank i j=level c i j := by
  classical
  have pick (i : Site) := row_code _ _ _ (forward i).1 (forward i).2.1
    (forward i).2.2.1 (forward i).2.2.2.1
  let f : Site → Fin 4 := fun i => Classical.choose (pick i)
  have correct (i : Site) := Classical.choose_spec (pick i)
  have one_side (i : Site) (k : Fin 4) :
      rank i (advance i (k.val+1))=level (encode f) i (advance i (k.val+1)) := by
    rw [forward_level]
    have cuts := correct i
    change rank i (advance i 1) = 1+(if (f i).val<1 then 1 else 0) ∧
      rank i (advance i 2)=2+(if (f i).val<2 then 1 else 0) ∧
      rank i (advance i 3)=3+(if (f i).val<3 then 1 else 0) at cuts
    fin_cases k
    · exact cuts.1
    · exact cuts.2.1
    · exact cuts.2.2
    · exact (forward i).2.2.2.2
  have cover : ∀ i j : Site,i=j ∨ (∃ k : Fin 4,j=advance i (k.val+1)) ∨
      (∃ k : Fin 4,i=advance j (k.val+1)) := by decide +kernel
  have matches (i j : Site) : rank i j=level (encode f) i j := by
    rcases cover i j with eq|⟨k,hit⟩|⟨k,hit⟩
    · subst j; exact (diag i).trans (diagonal_level _ _).symm
    · subst j; exact one_side i k
    · rw [symm i j,swap_level (encode f) i j,hit]
      exact one_side j k
  have different (z : Fin 4) : encode f≠87381*z.val := by
    intro eq
    obtain ⟨k,miss⟩ := constant_omits z
    obtain ⟨i,j,seen⟩ := all k
    exact miss i j (by rwa [←eq,←matches])
  have n0 := different 0
  have n1 := different 1
  have n2 := different 2
  have n3 := different 3
  norm_num at n0 n1 n2 n3
  have pass : (List.finRange 9).all (fun i => decide
      (level (encode f) i (reverseSite i 1)<level (encode f) i (reverseSite i 2) ∧
       level (encode f) i (reverseSite i 2)<level (encode f) i (reverseSite i 3)))=true := by
    apply List.all_eq_true.mpr
    intro i _
    simp only [←matches,decide_eq_true_eq]
    exact back i
  exact ⟨encode f,encode_lt f,by simp [admissible,n0,n1,n2,n3,pass],matches⟩

end Erdos132.NonagonGram
#print axioms Erdos132.NonagonGram.recover_rows
