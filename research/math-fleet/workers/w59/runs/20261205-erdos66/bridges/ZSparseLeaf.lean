import BooleanRowDual
import ZSparsePack

/-! Sparse weighted Boolean rows. A guarded base-two word stores every signed
coefficient of a separating inequality, with no carries or borrows. -/

open Finset BooleanRowDual Erdos66Certificates.SparsePack

namespace Erdos66Certificates.SparseDual

variable {R : Type} {N : ℕ}

def totalN (rows : List (R × ℕ)) (v : R → ℕ) : ℕ :=
  (rows.map (fun r => r.2 * v r.1)).sum

def totalZ (rows : List (R × ℕ)) (v : R → ℤ) : ℤ :=
  (rows.map (fun r => (r.2 : ℤ) * v r.1)).sum

def digit (w V : ℕ) (j : Fin N) : ℕ := (V >>> (w*j.val)) % (2^w)

private theorem totalN_mono (rows : List (R × ℕ)) {f g : R → ℕ} (h : ∀ r, f r ≤ g r) :
    totalN rows f ≤ totalN rows g := by
  induction rows with
  | nil => exact le_rfl
  | cons hd tl ih =>
    simpa only [totalN,List.map_cons,List.sum_cons] using
      add_le_add (Nat.mul_le_mul_left hd.2 (h hd.1)) ih

private theorem totalZ_mono (rows : List (R × ℕ)) {f g : R → ℤ} (h : ∀ r, f r ≤ g r) :
    totalZ rows f ≤ totalZ rows g := by
  induction rows with
  | nil => exact le_rfl
  | cons hd tl ih =>
    simpa only [totalZ,List.map_cons,List.sum_cons] using
      add_le_add (mul_le_mul_of_nonneg_left (h hd.1) (Int.natCast_nonneg hd.2)) ih

private theorem total_dot (a : R → Fin N → ℕ) (rows : List (R × ℕ)) (x : Fin N → Bool) :
    totalZ rows (fun i => dot (fun j => (a i j : ℤ)) x) =
      dot (fun j => (totalN rows (fun i => a i j) : ℤ)) x := by
  induction rows with
  | nil => simp [totalZ,totalN,dot]
  | cons hd tl ih =>
    simp only [totalZ,totalN,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [dot,Nat.cast_add,Nat.cast_mul,add_mul,Finset.mul_sum,Finset.sum_add_distrib,mul_assoc]

private theorem guarded_digit (a : R → Fin N → ℕ) (small : ∀ i j, a i j ≤ 1)
    (p : R → ℕ) (l u : List (R × ℕ)) (w g G V : ℕ)
    (hbase : 2^w = 2*g) (hg : 0<g)
    (hp : ∀ i, p i = pack (2^w) (a i))
    (hG : G = pack (2^w) (fun _ : Fin N => g))
    (hl : totalN l (fun _ => 1) < g) (hu : totalN u (fun _ => 1) ≤ g)
    (word : V + totalN u p = G + totalN l p) (j : Fin N) :
    (digit w V j : ℤ) - (g:ℤ) =
      (totalN l (fun i => a i j) : ℤ) - (totalN u (fun i => a i j) : ℤ) := by
  let c (j : Fin N) := totalN l (fun i => a i j)
  let d (j : Fin N) := totalN u (fun i => a i j)
  let guarded (j : Fin N) := g+c j-d j
  have lc (j : Fin N) : c j < g := (totalN_mono l (fun i => small i j)).trans_lt hl
  have uc (j : Fin N) : d j ≤ g := (totalN_mono u (fun i => small i j)).trans hu
  have range (j : Fin N) : guarded j < 2^w := by
    have h := lc j
    dsimp only [guarded]
    omega
  have cancel (j : Fin N) : guarded j+d j = g+c j := by
    have h := uc j
    dsimp only [guarded]
    omega
  have total (q : List (R × ℕ)) :
      totalN q p = pack (2^w) (fun j => totalN q (fun i => a i j)) := by
    unfold totalN
    simpa only [hp] using weighted_rows_pack (2^w) a q
  have packed : pack (2^w) guarded + totalN u p = G + totalN l p := by
    rw [total u,total l,hG,← pack_add,← pack_add]
    exact congrArg (pack (2^w)) (funext cancel)
  have hV : V = pack (2^w) guarded := Nat.add_right_cancel (word.trans packed.symm)
  have hbase' : 1<2^w := by omega
  have extract : digit w V j = guarded j := by
    rw [digit,Nat.shiftRight_eq_div_pow,pow_mul,hV]
    exact pack_digit hbase' _ range j
  have hc := cancel j
  rw [extract]
  change (guarded j : ℤ) - (g : ℤ) = (c j : ℤ) - (d j : ℤ)
  omega

/-- A finite list of weighted lower and upper rows rules out a Boolean subcube.
The supplied packed integer is authenticated by a single equality of natural numbers. -/
theorem rejects (a : R → Fin N → ℕ) (small : ∀ i j, a i j ≤ 1)
    (lo hi : R → ℤ) (p : R → ℕ) (l u : List (R × ℕ))
    (w g G V : ℕ) (fixed : Fin N → Option Bool)
    (hbase : 2^w = 2*g) (hg : 0<g)
    (hp : ∀ i, p i = pack (2^w) (a i))
    (hG : G = pack (2^w) (fun _ : Fin N => g))
    (hl : totalN l (fun _ => 1) < g) (hu : totalN u (fun _ => 1) ≤ g)
    (word : V + totalN u p = G + totalN l p)
    (gap : boxMax (fun j => (digit w V j : ℤ) - (g : ℤ)) fixed < totalZ l lo - totalZ u hi) :
    ¬ ∃ x, Feasible (fun i j => (a i j : ℤ)) lo hi x ∧ Fits fixed x := by
  rintro ⟨x,hx,hf⟩
  have hlower := totalZ_mono l (fun i => (hx i).1)
  have hupper := totalZ_mono u (fun i => (hx i).2)
  have hsum := sub_le_sub hlower hupper
  rw [total_dot,total_dot] at hsum
  have decoded := guarded_digit a small p l u w g G V hbase hg hp hG hl hu word
  have pair : dot (fun j => (digit w V j : ℤ)-(g:ℤ)) x =
      dot (fun j => (totalN l (fun i => a i j) : ℤ)) x -
        dot (fun j => (totalN u (fun i => a i j) : ℤ)) x := by
    simp only [dot,decoded,sub_mul,Finset.sum_sub_distrib]
  rw [← pair] at hsum
  exact (not_lt_of_ge (hsum.trans (dot_le_boxMax _ _ _ hf))) gap

end Erdos66Certificates.SparseDual

#print axioms Erdos66Certificates.SparseDual.rejects
