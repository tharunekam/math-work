export function strengthen(tail) {
 function change(s,a,b){if(!s.includes(a)||s.indexOf(a)!==s.lastIndexOf(a))throw Error('source anchor '+a.slice(0,90));return s.replace(a,b)}
 const start=tail.indexOf('set_option warningAsError true in\nset_option maxHeartbeats 4000000 in\nlemma w843_window'),end=tail.indexOf('\nend È\nend',start);
 if(start<0||end<0)throw Error('window source boundaries');
 const old=tail.slice(start,end),head=old.slice(old.indexOf('lemma w843_window'),old.indexOf(' := by\n classical'));
 let updated=old;
 updated=change(updated,'lemma w843_window {θ : ℝ}', 'lemma w843_window_with_zero_sum {θ A₀ : ℝ}');
 updated=change(updated,'(hD : ∃ A : ℝ, 0 < 1 - max A 2 * (1-θ) ∧ W843Density A) (hE : EF)',
  '(hA₀ : 0 < 1 - max A₀ 2 * (1-θ)) (density : W843Density A₀) (hE : EF)');
 updated=change(updated,'      (n : ℝ)^θ / 2 ≤ Ö ((n : ℝ) + (n : ℝ)^θ) - Ö n ∧','      ((n : ℝ)^θ / 2 ≤ Ö ((n : ℝ) + (n : ℝ)^θ) - Ö n ∧');
 updated=change(updated,'      ∃ p : ℕ, p.Prime ∧ n < p ∧ ((p-n : ℕ) : ℝ) ≤ (n : ℝ)^θ := by',
`      ∃ p : ℕ, p.Prime ∧ n < p ∧ ((p-n : ℕ) : ℝ) ≤ (n : ℝ)^θ) ∧
      (let x : ℝ := n
       let h := x^θ
       let T := x^(1-(1-1/max A₀ 2+θ)/2)
       let Z : ℝ → ℂ := fun y => ∑ᶠ ρ ∈ {ρ : ℂ | Î ρ=0 ∧ 0<ρ.re ∧ |ρ.im| ≤ T},
         (Ï Î ρ:ℂ)*(y:ℂ)^ρ/ρ
       ‖Z (x+h)-Z x‖ ≤ h/4) := by`);
 updated=change(updated,' obtain ⟨A₀,hA₀,B₀,C₀,hCD⟩:=hD',' obtain ⟨B₀,C₀,hCD⟩:=density');
 updated=change(updated,` refine ⟨bdy, p, Y, hnp, ?_⟩
 rw [Nat.cast_sub hnp.le]
 change (p : ℝ) - x ≤ h
 dsimp only [k] at hpy
 linarith`,` refine ⟨⟨bdy, p, Y, hnp, ?_⟩, ?_⟩
 ·rw [Nat.cast_sub hnp.le]
  change (p : ℝ) - x ≤ h
  dsimp only [k] at hpy
  linarith
 ·change ‖(∑ᶠ ρ ∈ {ρ : ℂ | Î ρ=0 ∧ 0<ρ.re ∧ |ρ.im| ≤ T},
      (Ï Î ρ:ℂ)*((k+h:ℝ):ℂ)^ρ/ρ)-
     (∑ᶠ ρ ∈ {ρ : ℂ | Î ρ=0 ∧ 0<ρ.re ∧ |ρ.im| ≤ T},
      (Ï Î ρ:ℂ)*(k:ℂ)^ρ/ρ)‖ ≤ h/4
  have finite_set : {ρ : ℂ | Î ρ=0 ∧ 0<ρ.re ∧ |ρ.im| ≤ T} = ↑F := by rw [rf]; rfl
  rw [finite_set, th, th]
  change ‖Z (k+h)-Z k‖ ≤ h/4
  exact awr.trans (by nlinarith [mul_le_mul_of_nonneg_left bdx hh0.le])`);
 const oldProjection=head+` := by
 obtain ⟨A, margin, density⟩ := hD
 exact (w843_window_with_zero_sum half cap hZ margin density hE).mono fun _ both => both.1
`;
 return tail.slice(0,start)+updated+'\n\n'+oldProjection+tail.slice(end);
}
