import hashlib
import json
import pathlib

root=pathlib.Path(__file__).resolve().parent
out=root/'integration'
out.mkdir(exist_ok=True)
imports=[]
bodies=[]
for path in [root/'factorial/FactorialChord.lean', root/'binomial/Weighted.lean']:
    lines=path.read_text().splitlines()
    imports.extend(line for line in lines if line.startswith('import '))
    bodies.append('\n'.join(line for line in lines if not line.startswith(('import ', '#'))).strip())
imports=list(dict.fromkeys(imports))
proposition='''∀ p a₀ a₁ : ℕ, 2 ≤ p → a₀ ≤ p - 1 → p ≤ a₁ →
    (∏ b ∈ Finset.Icc 1 a₁,
      (((a₀ + b * p).factorial : ℝ) /
        ((a₀.factorial : ℝ) * (b.factorial : ℝ))) ^
      ((a₁.choose b : ℝ) * (1 / (p : ℝ) ^ b) *
        (1 - 1 / (p : ℝ)) ^ (a₁ - b))) ≤
    (((a₀ + a₁ * p).factorial : ℝ) /
      ((a₀.factorial : ℝ) * (a₁.factorial : ℝ))) ^ (1 / (p : ℝ))'''
proof='''by
  intro p a₀ a₁ hp ha hpm
  have ha' : a₀ < p := by omega
  simpa only [div_pow, one_pow, Nat.mul_comm] using
    MO474969.weighted_product_le_endpoint_inv a₁ p hp hpm
      (fun b ↦ ((a₀ + p * b).factorial : ℝ) /
        ((a₀.factorial : ℝ) * (b.factorial : ℝ)))
      (MO474969.factorial_ratio_pos p a₀)
      (fun b hb ↦ MO474969.factorial_log_chord p a₀ a₁ b ha' hb)'''
header='''/-!
Exact factorial inequality asked by Pablo Spiga on MathOverflow, July 13, 2024.
Source: https://mathoverflow.net/questions/474969/inequality-involving-factorials
Prepared in the tharunekam w03 research lane. Standalone kernel verification
does not establish Left to Solve catalog admission or upstream acceptance.
-/'''
combined='\n'.join(imports)+'\n\n'+header+'\n\n'+'\n\n'.join(bodies)
complete=combined+'\n\n'+'theorem MO474969.factorial_binomial_inequality : '+proposition+' := '+proof+'\n'
(out/'Complete.lean').write_text(complete)
(out/'KernelCheck.lean').write_text(complete+'\n#print axioms MO474969.factorial_binomial_inequality\n#check MO474969.factorial_binomial_inequality\n')
(out/'proposition.txt').write_text(proposition+'\n')
statement='import Mathlib.Analysis.SpecialFunctions.Pow.Real\nimport Mathlib.Data.Nat.Choose.Sum\nimport Mathlib.Data.Nat.Factorial.BigOperators\n\n'+header+'\n\nnamespace OMA.S_mo_474969\n\nopen scoped BigOperators\n\ntheorem main : '+proposition+' := by\n  sorry\n\nend OMA.S_mo_474969\n'
(root/'submission/statements').mkdir(parents=True,exist_ok=True)
(root/'submission/statements/mo-474969.lean').write_text(statement)
submission='import OMAStatements.S_mo_474969\n'+'\n'.join(imports)+'\n\n'+header+'\n\n'+'\n\n'.join(bodies)+'\n\ntheorem OMA.solution : type_of% @OMA.S_mo_474969.main := '+proof+'\n'
(root/'submission/proofs').mkdir(parents=True,exist_ok=True)
(root/'submission/proofs/mo-474969.lean').write_text(submission)
for p in [out/'Complete.lean',out/'KernelCheck.lean',root/'submission/statements/mo-474969.lean',root/'submission/proofs/mo-474969.lean']:
    print(json.dumps({'path':str(p.relative_to(root)),'bytes':p.stat().st_size,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}))
