import SmallBlocks

namespace EricksonFamily.MonoThreeFour
open Finset SmallBlocks

theorem layout_join {n k m l : Nat} (h : Layout n k) (h' : Layout m l) :
    Layout (n+m) (k+l+n*m) := by
  obtain ⟨a,b,cap,eq⟩ := h
  obtain ⟨e,d,cap',eq'⟩ := h'
  refine ⟨a+e,b+d,by simp only [Nat.mul_add]; omega,?_⟩
  rw [triangle_sum]
  simp only [Nat.mul_add]
  omega

private def blockCheck (n k : Nat) : Bool :=
  (List.range 3).any (fun a => (List.range 3).any (fun b => decide (3*a+4*b≤n ∧ k+2*a+5*b=triangle n)))

private theorem sound {n k : Nat} (ok : blockCheck n k = true) : Layout n k := by
  unfold blockCheck at ok
  obtain ⟨a, _, ok⟩ := List.any_eq_true.mp ok
  obtain ⟨b, _, ok⟩ := List.any_eq_true.mp ok
  exact ⟨a, b, of_decide_eq_true ok⟩

private theorem triple : Indexed.Realized Layout 3 1 := by
  apply of_table (mono (n:=3)) (by decide +kernel) (by decide +kernel)
  have checked : ∀ S : Finset (Fin 3), blockCheck S.card (palette (mono (n:=3)) S).card = true := by
    decide +kernel
  exact fun S => sound (checked S)

private theorem four : Indexed.Realized Layout 4 1 := by
  apply of_table (mono (n:=4)) (by decide +kernel) (by decide +kernel)
  have checked : ∀ S : Finset (Fin 4), blockCheck S.card (palette (mono (n:=4)) S).card = true := by
    decide +kernel
  exact fun S => sound (checked S)

theorem realize {n k : Nat} (h : Layout n k) : Indexed.Realized Layout n k := by
  obtain ⟨a,b,cap,eq⟩ := h
  have hz : Layout 0 0 := ⟨0,0,by decide,rfl⟩
  have ho : Layout 1 0 := ⟨0,0,by decide,rfl⟩
  have empty := Indexed.trivial_realized hz ho (n:=0) (by decide)
  have single := Indexed.trivial_realized hz ho (n:=1) (by decide)
  have p : Supports (Indexed.Realized Layout) 3 2 := ⟨1,triple,rfl⟩
  have q : Supports (Indexed.Realized Layout) 4 5 := ⟨1,four,rfl⟩
  have r : Supports (Indexed.Realized Layout) 1 0 := ⟨0,single,rfl⟩
  apply combine_layout empty single (Indexed.join_realized layout_join) p q r (a:=a) (b:=b) (e:=0)
  · simpa using cap
  · simpa using eq

theorem avoids {c m h : Nat} (hc : 4≤c) (hm : 3 ≤ m) (mc : m<c) (sh : h=1 ∨ h=2)
    (full : c-h ∉ gaps) (gap : m-h ∈ gaps) :
    ¬OMA.S_opg_exact_colorings_of_graphs.P c m := by
  obtain ⟨n,hn⟩ := (classification (c-h)).mpr full
  obtain ⟨a,b,cap,eq⟩ := hn
  have hn' : Layout n (c-h) := ⟨a,b,cap,eq⟩
  have order := budget_of_loss (n:=n) (k:=c-h) (c:=c) (loss:=2*a+5*b) (by omega)
    (Nat.sub_le _ _) hc (by omega) (by omega)
  have hbounds : 1≤h ∧ h≤2 := by omega
  let b' := h-1
  have cs : c-h+b'+1=c := by dsimp [b']; omega
  have ms : m-h+b'+1=m := by dsimp [b']; omega
  have miss (i : Nat) : ¬Layout i (m-h) := fun data => (classification _).mp ⟨i,data⟩ gap
  have result := Indexed.avoid (realize hn') (b:=b') (by simpa only [cs] using order.2)
    order.1 (by omega) (by dsimp [b']; omega) (by omega) miss
  simpa only [cs,ms] using result

end EricksonFamily.MonoThreeFour
