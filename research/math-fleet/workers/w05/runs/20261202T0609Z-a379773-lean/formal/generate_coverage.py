"""Generate finite reflection tables for the corrected A379773 theorem."""
from pathlib import Path
from math import prod
root = Path(__file__).parent
ps=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61]

rows=["import FiniteRowCache","import FiniteStarts","","namespace A379773.FiniteBox",""]
for r in range(1,17):
    caps=[]
    for p in ps[:r]:
        l=0
        while p**l<=ps[r]*ps[r+1]:l+=1
        caps.append(2*l+1)
    fs=[]
    for k in range(r-1,0,-1):
        exp=caps[:k]
        raw=[ps[k-1],exp[-1],prod(p**e for p,e in zip(ps,exp)),prod(ps[:k]),
             prod(exp),prod(x-1 for x in exp),prod(x//2+1 for x in exp)]
        fs.append("⟨"+", ".join(map(str,raw))+"⟩")
    rows += [f'def frames{r} : List Frame := [' + ',\n  '.join(fs)+']','',
             f'theorem frames{r}_correct : packed (capBounds {r}).dropLast.reverse = frames{r} := by',
             '  rw [packed_eq_cached _ (by decide +kernel)]','  rfl','']
rows+=['end A379773.FiniteBox','']
(root/'FiniteRows.lean').write_text('\n'.join(rows))

for r in range(1,17):
    top=9 if r<=2 else 7
    a=['import FiniteRows','import Bank','','namespace A379773.FiniteBox','']
    for h in range(2,top+1):
        v=ps[r-1]**h*ps[r]
        a.extend([f'theorem run_{r}_{h} : fast FiniteBank.oracle {h} {r-1} frames{r} {h} {v} 1 1 1 = true := by',
                  '  decide +kernel',''])
    a.extend(['end A379773.FiniteBox',''])
    (root/f'CheckRank{r}.lean').write_text('\n'.join(a))

whole=['import FiniteAssembly',*[f'import CheckRank{r}' for r in range(1,17)],'','namespace A379773.FiniteBox','']
for r in range(1,17):
    top=9 if r<=2 else 7
    whole += [f'private theorem coverage_{r} (h : ℕ) (hlo : 2 ≤ h) (hhi : h ≤ {top}) :',
              f'    search FiniteBank.oracle h (capBounds {r}).dropLast.reverse [] h = true := by',
              f'  rw [← fast_eq_search, frames{r}_correct]',
              '  interval_cases h']
    for h in range(2,top+1):
        whole.append(f'  · exact run_{r}_{h}')
    whole+=['']
whole+=['theorem verified_coverage (r : ℕ) (hl : 1 ≤ r) (hu : r ≤ 16) (h : ℕ)',
        '    (hh : 2 ≤ h) (hc : h ≤ (capBounds r)[r-1]!) :',
        '    search FiniteBank.oracle h (capBounds r).dropLast.reverse [] h = true := by',
        '  interval_cases r']
for r in range(1,17):
    whole.append(f'  · exact coverage_{r} h hh hc')
whole+=['','end A379773.FiniteBox','','namespace A379773','',
        'theorem finite_dominated (es : List ℕ) (hs : Shape es) (hc : Capped es)',
        '    (hlen : es.length ≤ 16) (hb : 293388480000 < value (es++[1])) : Dominated es :=',
        '  finite_of_coverage FiniteBank.oracle FiniteBank.oracle_sound FiniteBox.verified_coverage es hs hc hlen hb',
        '','end A379773','']
(root/'Finite.lean').write_text('\n'.join(whole))
