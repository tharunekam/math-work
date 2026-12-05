import ProgressionTail

/-! Consecutive survivors and a one-prime extension of the Jacobsthal sieve. -/

namespace Fleet687.Progression

/-- Every translated interval of length Y(z)+1 contains a site missed by any
assignment to the primes up through z. Translation uses one representative of
each occupied residue row and cancellation of the offset. -/
theorem next_survivor (a : ℕ → ℕ) (z offset : ℕ) :
    ∃ n : ℕ, offset < n ∧ n ≤ offset + (Erdos687.Y z + 1) ∧
      ¬ ∃ q ≤ z, q.Prime ∧ n ≡ a q [MOD q] := by
  classical
  let t := Erdos687.Y z + 1
  by_contra absent
  have hit (j : ℕ) (hj : j ∈ Finset.Icc 1 t) :
      ∃ q ≤ z, q.Prime ∧ j + offset ≡ a q [MOD q] := by
    by_contra hole
    have h := Finset.mem_Icc.mp hj
    exact absent ⟨j+offset, by omega, by dsimp [t] at h; omega, hole⟩
  let b (q : ℕ) := if h : ∃ j : ℕ, j + offset ≡ a q [MOD q] then h.choose else 0
  have covered : Green46.IsCoveredByResidues z t := by
    refine ⟨b, ?_⟩
    intro j hj
    obtain ⟨q, qz, hq, eq⟩ := hit j hj
    have avail : ∃ k : ℕ, k + offset ≡ a q [MOD q] := ⟨j, eq⟩
    have same : j + offset ≡ b q + offset [MOD q] := by
      simpa only [b, dif_pos avail] using eq.trans avail.choose_spec.symm
    exact ⟨q, qz, hq, Nat.ModEq.add_right_cancel' offset same⟩
  have bounded : BddAbove {k : ℕ | Green46.IsCoveredByResidues z k} :=
    ⟨primorial z, fun _ hk => (Erdos687.lt_primorial_of_isCoveredByResidues hk).le⟩
  have le : t ≤ Erdos687.Y z := le_csSup bounded covered
  dsimp [t] at le
  omega

/-- The survivors of a fixed sieve prefix form a chain with successive gaps
at most Y(z)+1. Equality of a residue on all nearby pairs propagates along
that chain to every pair in the interval. -/
theorem all_modEq_of_local {a : ℕ → ℕ} {z y p : ℕ}
    (localRows : ∀ u v : ℕ, survivesThrough a z y u → survivesThrough a z y v →
      u < v → v-u ≤ Erdos687.Y z + 1 → u ≡ v [MOD p]) :
    ∀ u v : ℕ, survivesThrough a z y u → survivesThrough a z y v → u ≡ v [MOD p] := by
  let G := Erdos687.Y z + 1
  have ordered (v : ℕ) : ∀ u : ℕ, survivesThrough a z y u → survivesThrough a z y v →
      u ≤ v → u ≡ v [MOD p] := by
    induction v using Nat.strong_induction_on with
    | h v ih =>
      intro u hu hv uv
      rcases uv.eq_or_lt with rfl | uv
      · exact Nat.ModEq.refl _
      by_cases near : v-u ≤ G
      · exact localRows u v hu hv uv near
      have bound := Finset.mem_Icc.mp hv.1
      have gpos : 0 < G := by dsimp [G]; omega
      let offset := v - (G+1)
      obtain ⟨k, low, high, free⟩ := next_survivor a z offset
      change k ≤ offset+G at high
      have before : k < v := by dsimp [offset] at low high; omega
      have after : u < k := by dsimp [offset] at low high; omega
      have close : v-k ≤ G := by dsimp [offset] at low high; omega
      have hk : survivesThrough a z y k :=
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, free⟩
      exact (ih k before u hu hk after.le).trans (localRows k v hk hv before close)
  intro u v hu hv
  rcases le_total u v with uv | vu
  · exact ordered v u hu hv uv
  · exact (ordered u v hv hu vu).symm

/-- The two-site criterion can always choose nearby sites. The underlying
prime set and the interval length are unrestricted. -/
theorem no_cover_iff_local_split {x z y p : ℕ} (zp : z < p) (px : p ≤ x)
    (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p) :
    (¬ Green46.IsCoveredByResidues x y) ↔
    ∀ a : ℕ → ℕ, ∃ u v : ℕ, survivesThrough a z y u ∧ survivesThrough a z y v ∧
      u < v ∧ v-u ≤ Erdos687.Y z + 1 ∧ ¬ u ≡ v [MOD p] := by
  rw [no_cover_iff_last_prime_split zp px prime only]
  constructor
  · intro split a
    by_contra none
    have localRows : ∀ u v : ℕ, survivesThrough a z y u → survivesThrough a z y v →
        u < v → v-u ≤ Erdos687.Y z + 1 → u ≡ v [MOD p] := by
      intro u v hu hv uv near
      by_contra bad
      exact none ⟨u,v,hu,hv,uv,near,bad⟩
    obtain ⟨u,v,hu,hv,neq⟩ := split a
    exact neq (all_modEq_of_local localRows u v hu hv)
  · intro split a
    obtain ⟨u,v,hu,hv,_,_,neq⟩ := split a
    exact ⟨u,v,hu,hv,neq⟩

/-- Below the first possible positive even multiple of p, a single new
odd prime may remove at most one earlier survivor in a covered interval.
Conversely an arbitrary single remaining site can always be assigned to p. -/
theorem covered_iff_at_most_one_old_survivor {x z p y : ℕ}
    (two : 2 ≤ z) (zp : z < p) (px : p ≤ x) (prime : p.Prime)
    (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (coprime : Nat.Coprime 2 p) (gap : Erdos687.Y z + 1 < 2*p) :
    Green46.IsCoveredByResidues x y ↔
    ∃ a : ℕ → ℕ, ∀ u v : ℕ, survivesThrough a z y u → survivesThrough a z y v → u = v := by
  classical
  constructor
  · rintro ⟨a, full⟩
    refine ⟨a, ?_⟩
    have last {u : ℕ} (hu : survivesThrough a z y u) : u ≡ a p [MOD p] := by
      obtain ⟨q,qx,hq,eq⟩ := full u hu.1
      have zq : z < q := by
        by_contra! qz
        exact hu.2 ⟨q,qz,hq,eq⟩
      obtain rfl := only q qx hq zq
      exact eq
    have localRows : ∀ u v : ℕ, survivesThrough a z y u → survivesThrough a z y v →
        u < v → v-u ≤ Erdos687.Y z + 1 → u ≡ v [MOD y+1] := by
      intro u v hu hv uv near
      have ue : u % 2 ≠ a 2 % 2 := fun eq => hu.2 ⟨2,two,Nat.prime_two,eq⟩
      have ve : v % 2 ≠ a 2 % 2 := fun eq => hv.2 ⟨2,two,Nat.prime_two,eq⟩
      have same2 : u ≡ v [MOD 2] := by change u%2 = v%2; omega
      have both := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp
        ⟨same2, (last hu).trans (last hv).symm⟩
      have div := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) ((Nat.modEq_iff_dvd' uv.le).mp both)
      omega
    intro u v hu hv
    have eq := all_modEq_of_local localRows u v hu hv
    change u % (y+1) = v % (y+1) at eq
    have uy := (Finset.mem_Icc.mp hu.1).2
    have vy := (Finset.mem_Icc.mp hv.1).2
    simpa only [Nat.mod_eq_of_lt (show u < y+1 by omega),
      Nat.mod_eq_of_lt (show v < y+1 by omega)] using eq
  · rintro ⟨a, unique⟩
    by_contra absent
    obtain ⟨u,v,hu,hv,neq⟩ := (no_cover_iff_last_prime_split zp px prime only).mp absent a
    exact neq (by rw [unique u v hu hv])

/-- If the earlier prime gap is smaller than 2p, adding the sole next
odd prime p can leave the covered length at most 2(Y(z)+1)-1. -/
theorem next_prime_bound {x z p : ℕ} (two : 2 ≤ z) (zp : z < p) (px : p ≤ x)
    (prime : p.Prime) (only : ∀ q ≤ x, q.Prime → z < q → q = p)
    (coprime : Nat.Coprime 2 p) (gap : Erdos687.Y z + 1 < 2*p) :
    Erdos687.Y x < 2*(Erdos687.Y z + 1) := by
  apply Y_lt_of_noncover
  apply (no_cover_iff_last_prime_split zp px prime only).mpr
  intro a
  obtain ⟨u, up, ug, missu⟩ := next_survivor a z 0
  obtain ⟨v, uv, vg, missv⟩ := next_survivor a z u
  have hu2 : ¬ u ≡ a 2 [MOD 2] := fun h => missu ⟨2,two,Nat.prime_two,h⟩
  have hv2 : ¬ v ≡ a 2 [MOD 2] := fun h => missv ⟨2,two,Nat.prime_two,h⟩
  have same2 : u ≡ v [MOD 2] := by
    change u % 2 ≠ a 2 % 2 at hu2
    change v % 2 ≠ a 2 % 2 at hv2
    change u % 2 = v % 2
    omega
  refine ⟨u,v,⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,missu⟩,
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,missv⟩,?_⟩
  intro samep
  have both := (Nat.modEq_and_modEq_iff_modEq_mul coprime).mp ⟨same2,samep⟩
  have small := Nat.le_of_dvd (Nat.sub_pos_of_lt uv) ((Nat.modEq_iff_dvd' uv.le).mp both)
  omega

#print axioms next_survivor
#print axioms all_modEq_of_local
#print axioms no_cover_iff_local_split
#print axioms covered_iff_at_most_one_old_survivor
#print axioms next_prime_bound

end Fleet687.Progression
