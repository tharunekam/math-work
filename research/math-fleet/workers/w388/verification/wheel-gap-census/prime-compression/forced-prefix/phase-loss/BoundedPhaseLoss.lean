import AdmissibleIncrement

/-! Transfer a whole covered interval to prescribed residue classes on any
initial prime segment, paying at most one primorial period minus one. -/
namespace WheelPrefix
open WheelAdmissible

def PhaseCover (u x H : ℕ) (b : ℕ → ℕ) : Prop :=
  ∃ a : ℕ → ℕ, (∀ p ≤ u, p.Prime → a p ≡ b p [MOD p]) ∧
    ∀ n ∈ Finset.Icc 1 H, Hits a x n

noncomputable def pinnedY (u x : ℕ) (b : ℕ → ℕ) : ℕ :=
  sSup {H : ℕ | PhaseCover u x H b}

private theorem undo_shift (a d p : ℕ) (hp : 0 < p) :
    a + (p-d%p) + d ≡ a [MOD p] := by
  have h := (Nat.mod_modEq d p).symm.add_left (a+(p-d%p))
  have bounded := (Nat.mod_lt d hp).le
  rw [show a+(p-d%p)+d%p=a+p by omega] at h
  exact h.trans (Nat.add_modEq_left_iff.mpr dvd_rfl)

theorem match_prefix (u : ℕ) (a b : ℕ → ℕ) :
    ∃ d < primorial u, ∀ p ≤ u, p.Prime → b p + d ≡ a p [MOD p] := by
  classical
  let S := Nat.primesLE u
  let target (p : ℕ) := a p+(p-b p%p)
  have nz : ∀ p ∈ S, (fun p : ℕ => p) p ≠ 0 :=
    fun _ hp => (Nat.prime_of_mem_primesLE hp).ne_zero
  have cop : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime fun p : ℕ => p) :=
    fun _ hp _ hq ne => (Nat.coprime_primes (Nat.prime_of_mem_primesLE hp)
      (Nat.prime_of_mem_primesLE hq)).mpr ne
  let d := Nat.chineseRemainderOfFinset target (fun p : ℕ => p) S nz cop
  refine ⟨d.val,?_,?_⟩
  · simpa only [primorial_eq_prod_primesLE] using
      (Nat.chineseRemainderOfFinset_lt_prod target (fun p : ℕ => p) nz cop)
  · intro p hu prime
    have eq := d.property p (Nat.mem_primesLE.mpr ⟨hu,prime⟩)
    simpa only [Nat.add_comm (b p) d.val] using
      ((eq.add_right (b p)).trans (undo_shift (a p) (b p) p prime.pos))

theorem translate_cover {u x H : ℕ} (a b : ℕ → ℕ)
    (cover : ∀ n ∈ Finset.Icc 1 H, Hits a x n) :
    ∃ d < primorial u, PhaseCover u x (H-d) b := by
  obtain ⟨d,early,align⟩ := match_prefix u a b
  let shifted (p : ℕ) := a p+(p-d%p)
  refine ⟨d,early,shifted,?_,?_⟩
  · intro p hu prime
    exact Nat.ModEq.add_right_cancel' d ((undo_shift (a p) d p prime.pos).trans
      (align p hu prime).symm)
  · intro n hn
    have bounds := Finset.mem_Icc.mp hn
    obtain ⟨p,px,prime,hit⟩ := cover (n+d) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    exact ⟨p,px,prime,Nat.ModEq.add_right_cancel' d
      (hit.trans (undo_shift (a p) d p prime.pos).symm)⟩

private theorem plain {u x H : ℕ} {b : ℕ → ℕ} (h : PhaseCover u x H b) :
    Green46.IsCoveredByResidues x H := by
  obtain ⟨a,_,ha⟩ := h
  exact ⟨a,ha⟩

theorem bounded_prefix_loss (u x : ℕ) (b : ℕ → ℕ) :
    pinnedY u x b ≤ Erdos687.Y x ∧
      Erdos687.Y x ≤ pinnedY u x b + (primorial u-1) := by
  have allFinite : BddAbove {H : ℕ | Green46.IsCoveredByResidues x H} :=
    ⟨primorial x,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues h).le⟩
  have fixedFinite : BddAbove {H : ℕ | PhaseCover u x H b} :=
    ⟨primorial x,fun _ h => (Erdos687.lt_primorial_of_isCoveredByResidues (plain h)).le⟩
  have trivialFixed : PhaseCover u x 0 b := by
    refine ⟨b,fun _ _ _ => Nat.ModEq.rfl,?_⟩
    intro n hn
    have h := Finset.mem_Icc.mp hn
    omega
  have bestFixed : PhaseCover u x (pinnedY u x b) b :=
    Nat.sSup_mem (s := {H : ℕ | PhaseCover u x H b}) ⟨0,trivialFixed⟩ fixedFinite
  have best : Green46.IsCoveredByResidues x (Erdos687.Y x) :=
    Nat.sSup_mem (s := {H : ℕ | Green46.IsCoveredByResidues x H}) ⟨0,plain trivialFixed⟩ allFinite
  obtain ⟨a,ha⟩ := best
  obtain ⟨d,hd,newCover⟩ := translate_cover (u:=u) a b ha
  have fits : Erdos687.Y x-d ≤ pinnedY u x b := le_csSup fixedFinite newCover
  exact ⟨le_csSup allFinite (plain bestFixed),by omega⟩

#print axioms match_prefix
#print axioms translate_cover
#print axioms bounded_prefix_loss
end WheelPrefix
