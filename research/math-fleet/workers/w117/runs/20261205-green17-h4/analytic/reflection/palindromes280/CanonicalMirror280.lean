import Pure280
import H4Density

/-! Every counterexample to the original endpoint conclusion has a 17-progression with no reflected red pair. Both orientations have an unpaired red hit. -/
namespace Green17Mirror280
open Green17Dyadic

def bit (r : Fin 278 → Bool) (i : Nat) := r (Fin.ofNat 278 i)
def common (r : Fin 278 → Bool) (i : Nat) := bit r i && bit r (277-i)

private theorem pure_red (r : Fin 278 → Bool) (hr : RedFree r) : NoAP 278 2 (bit r) true := by
  intro a d hd fit; exact hr ⟨a,by omega⟩ ⟨d,by omega⟩ hd fit

private theorem pure_blue (r : Fin 278 → Bool) (hb : BlueFree r) : NoAP 278 16 (bit r) false := by
  intro a d hd fit; exact hb ⟨a,by omega⟩ ⟨d,by omega⟩ hd fit

private theorem endpoint (r : Fin 278 → Bool) {f : Nat → Bool}
    (sub : ∀ n, f n=true → bit r n=true) (h : Blocked 2 f true) : Conclusion r := by
  obtain ⟨d,hd,lim,pair⟩ := h
  refine ⟨⟨d,by omega⟩,hd,?_⟩
  intro t
  exact sub _ (pair t.val t.isLt)

theorem original_without_tail (hu : reflected.Unsat) (r : Fin 278 → Bool)
    (hr : RedFree r) (hb : BlueFree r)
    (sym : ∀ i, i<278 → bit r (277-i)=bit r i) :
    Conclusion r ∧ Blocked 16 (bit r) false := by
  have h := both_endpoints hu (bit r) sym (pure_red r hr) (pure_blue r hb)
  exact ⟨endpoint r (fun _ x => x) h.1,h.2⟩

theorem common_red_gap (hu : reflected.Unsat) (r : Fin 278 → Bool) (hr : RedFree r)
    (bad : ¬Conclusion r) :
    ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧ ∀ t : Fin 17, common r (a+t.val*d)=false := by
  classical
  by_contra noGap
  have sym (i : Nat) (hi : i<278) : common r (277-i)=common r i := by
    simp [common,show 277-(277-i)=i by omega,Bool.and_comm]
  have sub (n : Nat) (h : common r n=true) : bit r n=true := (Bool.and_eq_true_iff.mp h).1
  have red : NoAP 278 2 (common r) true := by
    intro a d hd fit h
    exact pure_red r hr a d hd fit (fun t => sub _ (h t))
  have blue : NoAP 278 16 (common r) false := by
    intro a d hd fit blue
    exact noGap ⟨a,d,hd,fit,blue⟩
  exact bad (endpoint r sub (both_endpoints hu _ sym red blue).1)

private theorem hit (r : Fin 278 → Bool) (hb : BlueFree r) (a d : Nat)
    (hd : 0<d) (fit : a+16*d<278) : ∃ t : Fin 17, bit r (a+t.val*d)=true := by
  obtain ⟨t,h⟩ := Classical.not_forall.mp (pure_blue r hb a d hd fit)
  exact ⟨t,by cases e : bit r (a+t.val*d) <;> simp_all⟩

theorem oriented_gap (hu : reflected.Unsat) (r : Fin 278 → Bool) (hr : RedFree r)
    (hb : BlueFree r) (bad : ¬Conclusion r) :
    ∃ a d : Nat, 0<d ∧ a+16*d<278 ∧
      (∀ t : Fin 17, common r (a+t.val*d)=false) ∧
      ∃ i j : Fin 17, i ≠ j ∧
        bit r (a+i.val*d)=true ∧ bit r (277-(a+i.val*d))=false ∧
        bit r (a+j.val*d)=false ∧ bit r (277-(a+j.val*d))=true := by
  obtain ⟨a,d,hd,fit,gap⟩ := common_red_gap hu r hr bad
  obtain ⟨i,left⟩ := hit r hb a d hd fit
  let b := 277-(a+16*d)
  obtain ⟨k,right⟩ := hit r hb b d hd (by dsimp [b];omega)
  let j : Fin 17 := ⟨16-k.val,by have := k.isLt;omega⟩
  have mul : j.val*d=16*d-k.val*d := by simp [j,Nat.sub_mul]
  have lim : k.val*d≤16*d := Nat.mul_le_mul_right d (by have := k.isLt;omega)
  have addr : b+k.val*d=277-(a+j.val*d) := by dsimp [b];omega
  rw [addr] at right
  have ib : bit r (277-(a+i.val*d))=false := by simpa [common,left] using gap i
  have jb : bit r (a+j.val*d)=false := by simpa [common,right] using gap j
  refine ⟨a,d,hd,fit,gap,i,j,?_,left,ib,jb,right⟩
  intro eq
  have sameSite := congrArg (fun k : Fin 17 => bit r (a+k.val*d)) eq
  rw [left,jb] at sameSite
  contradiction

#print axioms original_without_tail
#print axioms common_red_gap
#print axioms oriented_gap
end Green17Mirror280
