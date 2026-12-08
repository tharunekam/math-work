"""Render the extended obstruction table from the same data checked by the integer verifier."""
from pathlib import Path
import json
here=Path(__file__).resolve().parent
table=json.loads((here/'certificates.json').read_text())
rows=table['rows'];cert={int(k):v for k,v in table['lucas'].items()}
primes=sorted({p for row in rows for sub in row['paths'] for p in sub}|{row['r'] for row in rows})
def ls(items):return '['+', '.join(str(x) for x in items)+']'
def pterm(p):return f'prime_{p}' if p>=1000 else f'(by norm_num : Nat.Prime {p})'
L=['import Unitary53OddPaths','import ExtendedSeed53','',
   '/-! Exclude the 263 recorded classes for the exponent of the repeated odd prime 53. -/',
   'namespace Extended53','',
   'set_option maxRecDepth 20000','']
for p,c in sorted(cert.items()):
    qp=c['factors']
    L.extend([f'private theorem prime_{p} : Nat.Prime {p} :=',
      f'  Repeated53Levels.prime_of_lucas {p} {c["generator"]} {len(format(p,"x"))} '+ls(f'({q}, {v})' for q,v in qp),
      '    (by decide) (by decide) (by decide +kernel)',
      '    (by','      intro x hx','      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx',
      '      rcases hx with '+' | '.join('rfl' for _ in qp)])
    L.extend('      · exact '+pterm(q) for q,v in qp);L[-1]+=')'
    L.extend(['    (by decide +kernel) (by decide +kernel)',''])
# Small vertex sets avoid one gigantic list-membership proof and give tight reduction costs.
L.extend(['/-- All 263 forbidden divisors of the odd cofactor. -/',
          'def forbidden : List ℕ :=','  '+ls(row['d'] for row in rows),''])
groups=[rows[i:i+12] for i in range(0,len(rows),12)]
for i,group in enumerate(groups):
    verts=sorted({p for row in group for path in row['paths'] for p in path}|{row['r'] for row in group})
    L.extend([f'private def vertices_{i} : List ℕ := {ls(verts)}',
      f'private theorem ordinary_{i} : ∀ p ∈ vertices_{i}, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by',
      '  intro p hp',f'  simp only [vertices_{i}, List.mem_cons, List.not_mem_nil, or_false] at hp',
      '  rcases hp with '+' | '.join('rfl' for _ in verts)])
    L.extend('  · exact ⟨'+pterm(q)+', by decide, by decide⟩' for q in verts)
    L.extend(['',f'private def divisors_{i} : List ℕ := '+ls(row['d'] for row in group),
      'set_option maxHeartbeats 1200000 in',
      f'private theorem exclusions_{i} {{n : ℕ}} (h : Erdos1052.IsUnitaryPerfect n)',
      '    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :',
      f'    ∀ d ∈ divisors_{i}, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by',
      '  intro d hd',f'  simp only [divisors_{i}, List.mem_cons, List.not_mem_nil, or_false] at hd',
      '  rcases hd with '+' | '.join('rfl' for _ in group)])
    for row in group:
        d,r,paths=row['d'],row['r'],row['paths'];a=paths[0];q=a[0]
        if len(paths)==1:
            L.extend([f'  · apply Unitary53OddPaths.square_path h uniq ordinary_{i} (q := {q}) (p := {a[-1]}) (r := {r})',
              f'      {ls(a[1:])} (by decide) (by decide) (by decide +kernel) (by decide)'])
        else:
            b=paths[1];assert q==b[0]
            L.extend([f'  · apply Unitary53OddPaths.meeting_paths h uniq ordinary_{i} (q := {q}) (p := {a[-1]}) (s := {b[-1]}) (r := {r})',
              f'      {ls(a[1:])} {ls(b[1:])} (by decide) (by decide) (by decide +kernel) (by decide +kernel)',
              '      (by decide) (by decide) (by decide)'])
        L.append(f'    exact ExtendedSeed53.seed_dvd (d := {d}) (q := {q}) (by decide +kernel)')
    L.append('')
L.extend(['/-- All admissible exponents at level eighteen avoid the odd multiples listed in the table. -/',
  'theorem exclusions {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)',
  '    (uniq : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :',
  '    ∀ d ∈ forbidden, n.factorization 53 % (2*(262144*d)) ≠ 262144*d := by',
  '  intro d hd',
  '  have map : forbidden = '+ ' ++ '.join(f'divisors_{i}' for i in range(len(groups)))+' := by decide +kernel',
  '  rw [map] at hd','  simp only [List.mem_append] at hd',
  '  rcases hd with '+' | '.join('hd' for _ in groups)])
L.extend(f'  · exact exclusions_{i} h uniq d hd' for i in range(len(groups)))
L.extend(['','end Extended53',''])
(here/'Level18ExtendedExclusions.lean').write_text('\n'.join(L))
print('rows',len(rows),'vertices',len(primes),'groups',len(groups),'Lucas certificates',len(cert))
