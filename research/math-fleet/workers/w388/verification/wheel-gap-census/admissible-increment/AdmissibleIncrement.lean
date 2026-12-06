import FormalConjectures.ErdosProblems.«687»
import Mathlib.Data.Fintype.EquivFin

/-!
# Admissible tuple diameter bounds increments of the maximal primorial cover

Following a cover of width N, all the surviving integers still omit the prescribed
residue modulo each old prime. A short enough interval leaves at most one survivor
per available fresh prime. Assign these distinct primes to extend the old cover.
-/

namespace WheelAdmissible

abbrev Hits (a : ℕ → ℕ) (x n : ℕ) : Prop :=
  ∃ p ≤ x, p.Prime ∧ n ≡ a p [MOD p]

noncomputable def residual (a : ℕ → ℕ) (x N L : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc N (N + L)).filter (fun n => ¬Hits a x n)

theorem mem_residual {a : ℕ → ℕ} {x N L n : ℕ} :
    n ∈ residual a x N L ↔ N < n ∧ n ≤ N + L ∧ ¬ Hits a x n := by
  classical
  simp [residual, and_assoc]

def Admissible (S : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ n ∈ S, ¬ n ≡ r [MOD p]

/-- The least inclusive endpoint difference of an interval containing an admissible k-tuple. -/
noncomputable def minDiameter (k : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ b : ℕ, ∃ S : Finset ℕ, S.card = k ∧ Admissible S ∧ S ⊆ Finset.Icc b (b+d)}

theorem admissible_of_residual {S : Finset ℕ} {a : ℕ → ℕ} {x N L : ℕ}
    (hs : S ⊆ residual a x N L) (small : S.card ≤ x) : Admissible S := by
  classical
  intro p hp
  by_cases old : p ≤ x
  · refine ⟨a p % p, Nat.mod_lt _ hp.pos, ?_⟩
    intro n hn hit
    apply (mem_residual.mp (hs hn)).2.2
    refine ⟨p, old, hp, ?_⟩
    simpa only [Nat.ModEq, Nat.mod_mod] using hit
  · let R := S.image (fun n => n % p)
    have fewer : R.card < (Finset.range p).card := by
      have hcard : R.card ≤ S.card := Finset.card_image_le
      rw [Finset.card_range]
      omega
    obtain ⟨r, hr, missing⟩ := Finset.exists_mem_notMem_of_card_lt_card fewer
    have rp := Finset.mem_range.mp hr
    refine ⟨r, rp, ?_⟩
    intro n hn hit
    apply missing
    apply Finset.mem_image.mpr
    exact ⟨n,hn,by simpa only [Nat.ModEq, Nat.mod_eq_of_lt rp] using hit⟩

theorem at_most_residual {a : ℕ → ℕ} {x N m : ℕ} (old : m + 1 ≤ x) :
    (residual a x N (minDiameter (m+1))).card ≤ m := by
  classical
  let L := minDiameter (m+1)
  by_contra! many
  change m < (residual a x N L).card at many
  obtain ⟨S, hs, card⟩ := Finset.exists_subset_card_eq (show m+1 ≤ (residual a x N L).card by omega)
  have size : S.card ≤ x := by omega
  have admiss := admissible_of_residual hs size
  have inside {n : ℕ} (hn : n ∈ S) : N < n ∧ n ≤ N + L := by
    obtain ⟨h1,h2,_⟩ := mem_residual.mp (hs hn)
    exact ⟨h1,h2⟩
  have pos : 0 < L := by
    obtain ⟨n,hn⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
    obtain ⟨h1,h2⟩ := inside hn
    omega
  have narrow : S ⊆ Finset.Icc (N+1) (N+1+(L-1)) := by
    intro n hn
    obtain ⟨h1,h2⟩ := inside hn
    exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have impossible : L ≤ L - 1 := by
    change sInf {d : ℕ | ∃ b : ℕ, ∃ T : Finset ℕ,
      T.card = m+1 ∧ Admissible T ∧ T ⊆ Finset.Icc b (b+d)} ≤ L-1
    apply csInf_le (show BddBelow _ from ⟨0,fun _ _ => Nat.zero_le _⟩)
    exact ⟨N+1,S,card,admiss,narrow⟩
  omega

/-- Patch an arbitrary old assignment, preserving the old classes at every old prime. -/
theorem patch {a : ℕ → ℕ} {x z N L : ℕ} {P : Finset ℕ}
    (xz : x ≤ z) (old : ∀ n ∈ Finset.Icc 1 N, Hits a x n)
    (fresh : ∀ p ∈ P, x < p ∧ p ≤ z ∧ p.Prime)
    (enough : (residual a x N L).card ≤ P.card) :
    ∃ b : ℕ → ℕ, (∀ p ≤ x, b p = a p) ∧ ∀ n ∈ Finset.Icc 1 (N+L), Hits b z n := by
  classical
  let S := residual a x N L
  obtain ⟨e : S ↪ P⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S ≤ Fintype.card P by simpa only [Fintype.card_coe] using enough)
  let b (p : ℕ) := if h : ∃ n : S, (e n).1 = p then h.choose.1 else a p
  have keep {p : ℕ} (px : p ≤ x) : b p = a p := by
    have no : ¬ ∃ n : S, (e n).1 = p := by
      rintro ⟨n,eq⟩
      have gt := (fresh _ (e n).2).1
      omega
    exact dif_neg no
  have chosen (n : S) : b (e n).1 = n.1 := by
    have yes : ∃ t : S, (e t).1 = (e n).1 := ⟨n,rfl⟩
    have eq : yes.choose = n := e.injective (Subtype.ext yes.choose_spec)
    simp only [b,dif_pos yes,eq]
  refine ⟨b,fun _ hp => keep hp,?_⟩
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  by_cases hit : Hits a x n
  · obtain ⟨p,px,hp,eq⟩ := hit
    exact ⟨p,px.trans xz,hp,by simpa only [keep px] using eq⟩
  · have past : N < n := by
      by_contra! early
      exact hit (old n (Finset.mem_Icc.mpr ⟨lo,early⟩))
    let t : S := ⟨n,mem_residual.mpr ⟨past,hi,hit⟩⟩
    obtain ⟨_,pz,hp⟩ := fresh _ (e t).2
    exact ⟨(e t).1,pz,hp,by simpa only [chosen t] using (Nat.ModEq.rfl : n ≡ n [MOD (e t).1])⟩

theorem canonical_increment {x z : ℕ} {P : Finset ℕ} (xz : x ≤ z)
    (old : P.card + 1 ≤ x) (fresh : ∀ p ∈ P, x < p ∧ p ≤ z ∧ p.Prime) :
    Erdos687.Y x + minDiameter (P.card+1) ≤ Erdos687.Y z := by
  have bounds (w : ℕ) : BddAbove {n : ℕ | Green46.IsCoveredByResidues w n} :=
    ⟨primorial w, fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
  have attained : Green46.IsCoveredByResidues x (Erdos687.Y x) := by
    apply Nat.sSup_mem (s := {n : ℕ | Green46.IsCoveredByResidues x n}) _ (bounds x)
    refine ⟨0,fun _ => 0,?_⟩
    intro n hn
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
    omega
  obtain ⟨a,oldCover⟩ := attained
  obtain ⟨b,_,wide⟩ := patch xz oldCover fresh (at_most_residual old)
  exact le_csSup (s := {n : ℕ | Green46.IsCoveredByResidues z n}) (bounds z)
    (show Green46.IsCoveredByResidues z (Erdos687.Y x + minDiameter (P.card+1)) from ⟨b,wide⟩)

#print axioms admissible_of_residual
#print axioms at_most_residual
#print axioms patch
#print axioms canonical_increment

end WheelAdmissible
