import HighTail
import Rows
open Finset

namespace Phantom167772161

theorem phantom_all_weights (F : Finset ℕ) (b j : ℕ → ℕ) {M z : ℚ}
    (hM : 0 < M) (hz : 2 ≤ z) (hmz : 2*M ≤ z^2)
    (above : ∀ x ∈ F, M ≤ (x:ℚ)+1)
    (shape : ∀ x ∈ F, (x:ℚ)+1 = (2:ℚ)^(b x)*z^(j x))
    (hb : ∀ x ∈ F, 1 ≤ b x) :
    ∑ x ∈ F, 2/((x:ℚ)+1) ≤ 12/M := by
  classical
  let F0 := F.filter (fun x => j x = 0)
  let G := F.filter (fun x => j x ≠ 0)
  let F1 := G.filter (fun x => j x = 1)
  let H := G.filter (fun x => j x ≠ 1)
  let loss := fun (x : ℕ) => 2/((x:ℚ)+1)
  have hs0 : ∀ x ∈ F0, x ∈ F := fun _ hx => (mem_filter.mp hx).1
  have hs1 : ∀ x ∈ F1, x ∈ F := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have hsh : ∀ x ∈ H, x ∈ F := fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).1
  have h0 : ∑ x ∈ F0, loss x ≤ 4/M :=
    dyadic_row F0 b hM (c:=1) (by decide) (fun _ hx => above _ (hs0 _ hx)) (by
      intro x hx
      rw [shape _ (hs0 _ hx), (mem_filter.mp hx).2]
      simp)
  have h1 : ∑ x ∈ F1, loss x ≤ 4/M :=
    dyadic_row F1 b hM (c:=z) (by linarith) (fun _ hx => above _ (hs1 _ hx)) (by
      intro x hx
      rw [shape _ (hs1 _ hx), (mem_filter.mp hx).2]
      simp [mul_comm])
  have hinj : Set.InjOn (fun x => (b x,j x)) (H : Set ℕ) := by
    intro x hx y hy heq
    have eb : b x = b y := congrArg Prod.fst heq
    have ej : j x = j y := congrArg Prod.snd heq
    have e : (x:ℚ)+1 = (y:ℚ)+1 := by rw [shape _ (hsh _ hx), shape _ (hsh _ hy), eb, ej]
    exact_mod_cast (add_right_cancel e : (x:ℚ) = y)
  have hj : ∀ x ∈ H, 2 ≤ j x := by
    intro x hx
    have h0 := (mem_filter.mp (mem_filter.mp hx).1).2
    have h1 := (mem_filter.mp hx).2
    change j x ≠ 0 at h0
    change j x ≠ 1 at h1
    omega
  have hh : ∑ x ∈ H, loss x ≤ 4/M := calc
    _ = ∑ x ∈ H, 2 / ((2:ℚ)^(b x)*z^(j x)) := sum_congr rfl (by
      intro x hx
      dsimp only [loss]
      rw [shape _ (hsh _ hx)])
    _ ≤ _ := (phantom_high_weights H b j hinj (fun x hx => hb x (hsh _ hx)) hj z hz).trans
      (phantom_high_weights_at_cutoff hz hM hmz)
  have hpart : (∑ x ∈ F0, loss x) + ∑ x ∈ G, loss x = ∑ x ∈ F, loss x :=
    sum_filter_add_sum_filter_not ..
  have hgpart : (∑ x ∈ F1, loss x) + ∑ x ∈ H, loss x = ∑ x ∈ G, loss x :=
    sum_filter_add_sum_filter_not ..
  change ∑ x ∈ F, loss x ≤ 12/M
  rw [←hpart, ←hgpart]
  have he : (12:ℚ)/M = 4/M+4/M+4/M := by ring
  linarith

end Phantom167772161
#print axioms Phantom167772161.phantom_all_weights
