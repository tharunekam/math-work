from pathlib import Path
p=Path(__file__).resolve().parent
for group in range(5):
    rows=[]
    for a in range(3*group,3*group+3):
        rows.append(f'theorem fiveAt{a} : ∀ b : Point, ({a} : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad {a} b c d e = 0 := by decide +kernel')
    (p/f'BoundaryFive{group}.lean').write_text('import BoundaryTypes\nnamespace W386Boundary\n\n'+'\n\n'.join(rows)+'\n\nend W386Boundary\n')
s=''.join(f'import BoundaryFive{group}\n' for group in range(5))+'namespace W386Boundary\n\ntheorem fiveOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad a b c d e = 0 := by\n  intro a\n  match a with\n'+''.join(f'  | ⟨{a}, _⟩ => exact fiveAt{a}\n' for a in range(15))+'  | ⟨n+15,h⟩ => omega\n\nend W386Boundary\n';(p/'BoundaryMask5.lean').write_text(s)
