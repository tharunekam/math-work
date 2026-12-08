"""Translate the checked binary path data to Lean proof terms."""
from pathlib import Path
import json
D=Path(__file__).resolve().parent
data=json.loads((D/'least-primes.json').read_text())
rows=data['rows']
def prime(x):
    return f'lucas_{x}' if x>=1000 else f'(by norm_num : Nat.Prime {x})'
def lst(xs):
    return '['+', '.join(map(str,xs))+']'
L=[(D/'Core.lean.in').read_text(),'','set_option maxRecDepth 20000','']
for p,(g,powers) in sorted(((int(k),x) for k,x in data['lucas'].items())):
    fs=lst(f'({q}, {e})' for q,e in powers)
    L.extend([f'private theorem lucas_{p} : Nat.Prime {p} :=',
        f'  Repeated53Levels.prime_of_lucas {p} {g} {len(format(p,"x"))} {fs}',
        '    (by decide) (by decide) (by decide +kernel)',
        '    (by', '      intro x hx','      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx',
        '      rcases hx with '+' | '.join('rfl' for _ in powers)])
    L.extend('      · exact '+prime(q) for q,e in powers)
    L[-1]+=')'
    L.extend(['    (by decide +kernel) (by decide +kernel)',''])
L.extend(['/-- Certified prime divisors excluded from the odd half of the binary exponent. -/',
  'def forbidden : List ℕ :=', '  '+lst(x['p'] for x in rows),'',
  'set_option maxHeartbeats 12000000 in',
  'private theorem impossible {n p u : ℕ} (h : Erdos1052.IsUnitaryPerfect n)',
  '    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53)',
  '    (factor : n.factorization 2 = (2*p)*u) (ou : Odd u)',
  '    (m2 : 2 ∈ n.primeFactors) (m13 : 13 ∈ n.primeFactors) (hp : p ∈ forbidden) : False := by',
  '  simp only [forbidden, List.mem_cons, List.not_mem_nil, or_false] at hp',
  '  rcases hp with '+' | '.join('rfl' for _ in rows)])
def edge(q,r):
    if q==2:return f'(bin_edge factor ou (by decide +kernel : {r} ∣ 2^(2*{p})+1))'
    return f'(ordinary_edge h uniq m{q} (by decide) (by decide) (by decide : {r} ∣ {q}+1))'
for row in rows:
    p,paths=row['p'],row['paths']
    written={2,13}
    lines=[]
    for path in paths:
        for q,r in zip(path[:-2],path[1:-1]):
            if r in written:continue
            assert q in written
            lines.append(f'have m{r} : {r} ∈ n.primeFactors := successor h m{q} {prime(r)} (by decide) {edge(q,r)}')
            written.add(r)
    r=paths[0][-1];q=paths[0][-2]
    lines.append(f'apply no_square uniq {prime(r)} (by decide) (by decide)')
    if len(paths)==1:
        lines.append(f'exact {edge(q,str(r)+"^2")}.trans (single_dvd h m{q})')
    else:
        z=paths[1][-2]
        lines.append(f'exact double_edge h m{q} m{z} (by decide) {edge(q,r)} {edge(z,r)}')
    L.append('  · '+lines[0])
    L.extend('    '+s for s in lines[1:])
L.extend(['','/-- None of the certified primes divides an admissible odd half-exponent. -/',
  'theorem excludes {n m : ℕ} (h : Erdos1052.IsUnitaryPerfect n)',
  '    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53) (hn13 : 13 ∣ n)',
  '    (binary : padicValNat 2 n = 2*m) (om : Odd m) {p : ℕ} (hp : p ∈ forbidden) : ¬p ∣ m := by',
  '  rintro ⟨u, hm⟩',
  '  have ou : Odd u := (Nat.odd_mul.mp (show Odd (p*u) by rwa [← hm])).2',
  '  have mpos : 0 < m := by obtain ⟨v, hv⟩ := om; omega',
  '  have vm : n.factorization 2 = 2*m := (Nat.factorization_def n Nat.prime_two).trans binary',
  '  have div2 : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization h.2.ne\').mpr (by omega)',
  '  have factor : n.factorization 2 = (2*p)*u := by rw [vm, hm, Nat.mul_assoc]',
  '  exact impossible h uniq factor ou (mem_pf h.2.ne\' Nat.prime_two div2)',
  '    (mem_pf h.2.ne\' (by norm_num) hn13) hp','',
  '/-- The only prime divisors 1 modulo 8 that remain through 4096. -/',
  'set_option maxHeartbeats 4000000 in',
  'theorem finite_alternatives {n m p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)',
  '    (uniq : ∀ x, x.Prime ∧ x ≠ 2 ∧ x^2 ∣ n ↔ x = 53) (hn13 : 13 ∣ n)',
  '    (binary : padicValNat 2 n = 2*m) (om : Odd m) (hp : p.Prime) (hd : p ∣ m)',
  '    (le : p ≤ 4096) (res : p % 8 = 1) : p = 2657 ∨ p = 3761 := by',
  '  have table : ∀ j : Fin 4097, j.val.Prime → j.val % 8 = 1 →',
  '      j.val ∈ forbidden ∨ j.val = 2657 ∨ j.val = 3761 := by decide +kernel',
  '  rcases table ⟨p, by omega⟩ hp res with mem | rest',
  '  · exact (excludes h uniq hn13 binary om mem hd).elim',
  '  · exact rest','','end BinaryLeastPrime53',''])
(D/'BinaryLeastPrimeCertificates.lean').write_text('\n'.join(L))
