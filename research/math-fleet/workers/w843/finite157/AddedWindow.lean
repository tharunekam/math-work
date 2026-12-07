prelude
import WeightedCover
import Init.Data.Nat.Lemmas
import Init.Omega

namespace Fleet687.Weighted

/-- The only target sites that require a replacement are the finitely many
points congruent to the newly allowed residue inside the shifted source window. -/
def AddedWindowOK (source target : Spec) (fixed : Profile) (q r off : Nat) : Bool :=
  decide (off + source.length ≤ target.length ∧ 0 < q ∧
    (∀ p ∈ source.primes, 0 < p) ∧
    (∀ p ∈ target.primes, p = q ∨ p ∈ source.primes) ∧
    ∀ k ∈ List.range (target.length / q + 1),
      q*k+r ≤ off ∨ off+source.length < q*k+r ∨
        ∃ z ∈ fixed, z.1 ∈ source.primes ∧ (q*k+r) % z.1 = z.2)

/-- A putative extended-prime cover pulls back to the shorter, old-prime
window. The natural translation works for every positive source modulus. -/
theorem blocked_of_added_window {source target : Spec} {fixed : Profile} {q r off : Nat}
    (ok : AddedWindowOK source target fixed q r off = true)
    (old : BlockedFromPrimes source []) : BlockedFromPrimes target ((q,r)::fixed) := by
  obtain ⟨ends,qp,positive,carrier,replace⟩ := of_decide_eq_true ok
  intro a agrees cover
  let back (p : Nat) := a p % p + off*(p-1)
  have pull {p n : Nat} (hp : p ∈ source.primes) (hit : (n+off)%p = a p%p) :
      n%p = back p%p := by
    have pos := positive p hp
    have eq : n+off*p = (n+off)+off*(p-1) := by
      calc
        _ = n+off*((p-1)+1) := by rw [Nat.sub_add_cancel (by omega : 1≤p)]
        _ = _ := by rw [Nat.mul_succ]; omega
    calc
      _ = (n+off*p)%p := (Nat.add_mul_mod_self_right n off p).symm
      _ = ((n+off)+off*(p-1))%p := by rw [eq]
      _ = ((n+off)%p+off*(p-1))%p := (Nat.mod_add_mod _ _ _).symm
      _ = _ := by rw [hit]
  apply old back (by intro z hz; simp at hz)
  intro n lo hi
  obtain ⟨p,hp,hit⟩ := cover (n+off) (by omega) (by omega)
  rcases carrier p hp with same | prior
  · subst p
    have qr : (n+off)%q = r := hit.trans (agrees (q,r) (List.mem_cons_self ..))
    let k := (n+off)/q
    have bounded : k ≤ target.length/q := (Nat.le_div_iff_mul_le qp).mpr
      ((Nat.div_mul_le_self (n+off) q).trans (by omega))
    have repr : q*k+r=n+off := by
      have h := Nat.mod_add_div (n+off) q
      rw [qr] at h
      dsimp only [k]
      omega
    have window := replace k (List.mem_range.mpr (by omega))
    rw [repr] at window
    rcases window with left | right | ⟨z,hz,hp',covered⟩
    · omega
    · omega
    · refine ⟨z.1,hp',pull hp' ?_⟩
      exact covered.trans (agrees z (List.mem_cons_of_mem _ hz)).symm
  · exact ⟨p,prior,pull prior hit⟩

end Fleet687.Weighted

#print axioms Fleet687.Weighted.blocked_of_added_window
