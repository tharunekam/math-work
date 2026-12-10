import DensityResidueCount

namespace BinaryCofactorDensity

private def unitsBelow (m : Nat) := (List.range m).filter (fun r => decide (m.gcd r = 1))

private theorem units_length (m : Nat) : (unitsBelow m).length = coprimeCount m := by
  simpa [unitsBelow,coprimeCount] using filter_length (fun r => decide (m.gcd r = 1)) m

private theorem dvd_gap {x y m : Nat} (he : x%m = y%m) : m ∣ x-y := by
  obtain ⟨a,b,h⟩ := Nat.mod_eq_mod_iff.mp he
  have hd := Nat.dvd_sub (Nat.dvd_mul_left m b) (Nat.dvd_mul_left m a)
  rwa [show b*m-a*m = x-y by omega] at hd

private theorem crt_injective {m p x y : Nat} (h : m.Coprime p)
    (hx : x<m*p) (hy : y<m*p) (eqn : (x%m,x%p)=(y%m,y%p)) : x=y := by
  have h₁ : x%m=y%m := congrArg Prod.fst eqn
  have h₂ : x%p=y%p := congrArg Prod.snd eqn
  have xy := h.mul_dvd_of_dvd_of_dvd (dvd_gap h₁) (dvd_gap h₂)
  have yx := h.mul_dvd_of_dvd_of_dvd (dvd_gap h₁.symm) (dvd_gap h₂.symm)
  rcases Nat.lt_trichotomy x y with less | same | more
  · have := Nat.le_of_dvd (by omega : 0 < y-x) yx
    omega
  · exact same
  · have := Nat.le_of_dvd (by omega : 0 < x-y) xy
    omega

private theorem lengths (l : List Nat) (s : List Nat) :
    (l.flatMap (fun a => s.map (fun b => (a,b)))).length = l.length*s.length := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

/-- A reduced residue modulo m*p determines a distinct reduced residue modulo m
and a nonzero residue modulo p. This inequality suffices for the sieve. -/
theorem coprimeCount_mul_le (m p : Nat) (hm : 0<m) (hp : 1<p) (h : m.Coprime p) :
    coprimeCount (m*p) ≤ coprimeCount m * (p-1) := by
  let u := unitsBelow (m*p)
  let residues := fun x : Nat => (x%m,x%p)
  let nonzero := List.range' 1 (p-1)
  have unique : (u.map residues).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun ha hb hn e => hn (crt_injective h
      (List.mem_range.mp (List.mem_filter.mp ha).1)
      (List.mem_range.mp (List.mem_filter.mp hb).1) e))
      (List.Pairwise.filter _ List.nodup_range)
  have sub : u.map residues ⊆ (unitsBelow m).flatMap (fun a => nonzero.map (fun b => (a,b))) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    have hxg : (m*p).Coprime x := of_decide_eq_true (List.mem_filter.mp hx).2
    have hg : m.gcd (x%m) = 1 := by
      rw [Nat.gcd_comm, ← Nat.gcd_rec]
      exact hxg.coprime_mul_right
    have non : 0 < x%p := by
      apply Nat.pos_of_ne_zero
      intro he
      have hpdiv := Nat.dvd_of_mod_eq_zero he
      have hpone : p=1 := (Nat.gcd_eq_left hpdiv).symm.trans hxg.coprime_mul_left
      omega
    have hlt := Nat.mod_lt x (Nat.zero_lt_of_lt hp)
    refine List.mem_flatMap.mpr ⟨x%m, List.mem_filter.mpr
      ⟨List.mem_range.mpr (Nat.mod_lt _ hm), decide_eq_true hg⟩, ?_⟩
    refine List.mem_map.mpr ⟨x%p, List.mem_range'.mpr ⟨x%p-1, by omega, by omega⟩, rfl⟩
  have bound := unique.length_le_of_subset sub
  rw [lengths] at bound
  simpa only [u, List.length_map, units_length, nonzero, List.length_range'] using bound

theorem coprimeCount_one : coprimeCount 1 = 1 := by decide

theorem coprimeCount_pos {m : Nat} (hm : 0 < m) : 0 < coprimeCount m := by
  rw [← units_length]
  cases h : m with
  | zero => omega
  | succ k =>
    cases k with
    | zero => decide
    | succ k =>
      have hmem : 1 ∈ unitsBelow (k+2) := List.mem_filter.mpr
        ⟨List.mem_range.mpr (by omega), by simp⟩
      exact List.length_pos_of_mem hmem

#print axioms coprimeCount_mul_le
#print axioms coprimeCount_pos

end BinaryCofactorDensity
