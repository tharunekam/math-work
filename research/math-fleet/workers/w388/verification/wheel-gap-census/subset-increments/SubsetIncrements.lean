import AdmissibleIncrement
import CanonicalEndpoints

/-! Concatenation of diameter transfers with a free old site at a chosen prefix. -/
namespace WheelSubset
open WheelAdmissible WheelBoundary

noncomputable def width : List ℕ → ℕ
  | [] => 0
  | m :: ms => minDiameter (m+1) + width ms

theorem residual_add_card (a : ℕ → ℕ) (x n h t : ℕ) :
    (residual a x n (h+t)).card =
      (residual a x n h).card + (residual a x (n+h) t).card := by
  classical
  have eq : residual a x n (h+t) = residual a x n h ∪ residual a x (n+h) t := by
    ext j
    simp only [mem_residual, Finset.mem_union]
    constructor
    · rintro ⟨lo,hi,miss⟩
      by_cases first : j ≤ n+h
      · exact Or.inl ⟨lo,first,miss⟩
      · exact Or.inr ⟨by omega,by omega,miss⟩
    · rintro (⟨lo,hi,miss⟩ | ⟨lo,hi,miss⟩)
      · exact ⟨lo,by omega,miss⟩
      · exact ⟨by omega,by omega,miss⟩
  have dis : Disjoint (residual a x n h) (residual a x (n+h) t) := by
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    have hi := (mem_residual.mp h1).2.1
    have lo := (mem_residual.mp h2).1
    omega
  rw [eq,Finset.card_union_of_disjoint dis]

theorem residual_block_quota (a : ℕ → ℕ) (x n : ℕ) (ms : List ℕ)
    (hx : ∀ m ∈ ms, m+1 ≤ x) : (residual a x n (width ms)).card ≤ ms.sum := by
  induction ms generalizing n with
  | nil => simp [width,WheelAdmissible.residual]
  | cons m ms ih =>
    rw [width,residual_add_card,List.sum_cons]
    apply Nat.add_le_add
    · exact at_most_residual (hx m (List.mem_cons_self ..))
    · exact ih _ (fun i hi => hx i (List.mem_cons_of_mem m hi))

theorem old_singleton (a : ℕ → ℕ) (x n : ℕ) (hit : Hits a x (n+1)) :
    residual a x n 1 = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨lo,hi,no⟩ := mem_residual.mp hj
  exact no (by rwa [show j=n+1 by omega])

private theorem toY {z L : ℕ} (h : Green46.IsCoveredByResidues z L) :
    L ≤ Erdos687.Y z :=
  le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n})
    ⟨primorial z,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩ h

/-- Segments of the listed lengths can be patched in either order; one site hit
by the original rows between the segments is retained for free. -/
theorem prefix_hit_gain {a : ℕ → ℕ} {x z N : ℕ} {P : Finset ℕ} (xs ys : List ℕ)
    (xz : x ≤ z) (old : CoversWith a x N) (room : xs.sum+ys.sum ≤ P.card)
    (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime)
    (hx : ∀ m ∈ xs, m+1≤x) (hy : ∀ m ∈ ys, m+1≤x)
    (hit : Hits a x (N+width xs+1)) : N+width xs+width ys+1 ≤ Erdos687.Y z := by
  have left := residual_block_quota a x N xs hx
  have right := residual_block_quota a x (N+width xs+1) ys hy
  have bound : (residual a x N (width xs+(1+width ys))).card ≤ P.card := by
    rw [residual_add_card, residual_add_card a x (N+width xs) 1 (width ys),
      old_singleton a x (N+width xs) hit, Finset.card_empty, Nat.zero_add]
    exact (Nat.add_le_add left right).trans room
  obtain ⟨b,_,h⟩ := patch xz old fresh bound
  have out := toY (show Green46.IsCoveredByResidues z (N+(width xs+(1+width ys))) from ⟨b,h⟩)
  omega

/-- At total equality, every possible prefix of a permutation misses every old row. -/
theorem tight_prefix_unhit {a : ℕ → ℕ} {x z N : ℕ} {P : Finset ℕ} (xs ys : List ℕ)
    (xz : x ≤ z) (old : CoversWith a x N) (room : xs.sum+ys.sum ≤ P.card)
    (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime)
    (hx : ∀ m ∈ xs, m+1≤x) (hy : ∀ m ∈ ys, m+1≤x)
    (tight : Erdos687.Y z = N+width xs+width ys) : ¬ Hits a x (N+width xs+1) := by
  intro hit
  have := prefix_hit_gain xs ys xz old room fresh hx hy hit
  omega

theorem baseline {a : ℕ → ℕ} {x z N : ℕ} {P : Finset ℕ} (ms : List ℕ)
    (xz : x ≤ z) (old : CoversWith a x N) (room : ms.sum ≤ P.card)
    (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime) (hx : ∀ m ∈ ms, m+1≤x) :
    N+width ms ≤ Erdos687.Y z := by
  obtain ⟨b,_,h⟩ := patch xz old fresh ((residual_block_quota a x N ms hx).trans room)
  exact toY ⟨b,h⟩

private theorem hit_mod_three {d u v b : ℕ} (hu : u%3 ≠ 0) (hv : v%3 ≠ 0) :
    d%3=b%3 ∨ (d+u)%3=b%3 ∨ (d+v)%3=b%3 ∨ (d+u+v)%3=b%3 := by
  have finite : ∀ a c e f : Fin 3, c.val ≠ 0 → e.val ≠ 0 →
      a.val=f.val ∨ (a.val+c.val)%3=f.val ∨ (a.val+e.val)%3=f.val ∨
        ((a.val+c.val)%3+e.val)%3=f.val := by decide
  have h := finite ⟨d%3,Nat.mod_lt _ (by decide)⟩ ⟨u%3,Nat.mod_lt _ (by decide)⟩
    ⟨v%3,Nat.mod_lt _ (by decide)⟩ ⟨b%3,Nat.mod_lt _ (by decide)⟩ hu hv
  have last : (d+u+v)%3=((d%3+u%3)%3+v%3)%3 := by
    rw [Nat.add_mod (d+u) v 3,Nat.add_mod d u 3]
  simpa only [Nat.add_mod d u 3,Nat.add_mod d v 3,last] using h

/-- Two block sizes may differ. If neither diameter is divisible by three,
their two one-sided diameter lower bounds cannot both be attained in total. -/
theorem canonical_two_blocks_mod_three {x z m n : ℕ} {P : Finset ℕ}
    (xz : x≤z) (oldThree : 3≤x) (hm : m+1≤x) (hn : n+1≤x)
    (room : m+n ≤ P.card) (fresh : ∀ p ∈ P, x<p ∧ p≤z ∧ p.Prime)
    (um : minDiameter (m+1)%3 ≠ 0) (vn : minDiameter (n+1)%3 ≠ 0) :
    Erdos687.Y x+minDiameter (m+1)+minDiameter (n+1)+1 ≤ Erdos687.Y z := by
  let N := Erdos687.Y x
  obtain ⟨a,old⟩ := canonical_attainment x
  have cover : CoversWith a x N := old
  let u := minDiameter (m+1)
  let v := minDiameter (n+1)
  change N+u+v+1 ≤ Erdos687.Y z
  have allSmall : ∀ j ∈ [m,n], j+1≤x := by simpa using And.intro hm hn
  have base := baseline [m,n] xz cover (by simpa using room) fresh allSmall
  have eqw : width [m,n] = u+v := by simp [width,u,v]
  rw [eqw] at base
  by_contra fail
  have tight : Erdos687.Y z = N+u+v := by omega
  have excluded (l r : List ℕ) (sum : l.sum+r.sum=m+n) (w : width l+width r=u+v)
      (ls : ∀ j ∈ l, j+1≤x) (rs : ∀ j ∈ r, j+1≤x) :
      (N+width l+1)%3 ≠ a 3%3 := by
    intro hit
    apply tight_prefix_unhit l r xz cover (by omega) fresh ls rs (by omega)
    exact ⟨3,oldThree,Nat.prime_three,hit⟩
  have empty : ∀ j ∈ ([] : List ℕ), j+1≤x := by simp
  have sm : ∀ j ∈ [m], j+1≤x := by simpa using hm
  have sn : ∀ j ∈ [n], j+1≤x := by simpa using hn
  have e0 := excluded [] [m,n] (by simp) (by simp [width,u,v]) empty allSmall
  have e1 := excluded [m] [n] (by simp) (by simp [width,u,v]) sm sn
  have e2 := excluded [n] [m] (by simp [Nat.add_comm]) (by simp [width,u,v,Nat.add_comm]) sn sm
  have e3 := excluded [m,n] [] (by simp) (by simp [width,u,v]) allSmall empty
  have dis := hit_mod_three (d:=N+1) (b:=a 3) um vn
  simp only [width,Nat.add_zero] at e0 e1 e2 e3
  change (N+1)%3=a 3%3 ∨ (N+1+u)%3=a 3%3 ∨
    (N+1+v)%3=a 3%3 ∨ (N+1+u+v)%3=a 3%3 at dis
  rcases dis with d|d|d|d <;> omega

#print axioms residual_add_card
#print axioms residual_block_quota
#print axioms old_singleton
#print axioms prefix_hit_gain
#print axioms tight_prefix_unhit
#print axioms baseline
#print axioms canonical_two_blocks_mod_three
end WheelSubset
