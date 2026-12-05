"""Avoid expanding the original signed Dirichlet polynomials to project a finite list."""
from pathlib import Path
import sys

path = Path(sys.argv[1]) / 'EuclideanMidpointRigidity' / 'DirichletTables.lean'
source = path.read_text()
anchor = 'private def boundaryTest (negative : Bool)'
if source.count(anchor) != 1:
    raise ValueError('expected original boundary test')
lemma = "private theorem lookup_after_prefix {α : Type} (beforeList suffix : List α) (value fallback : α) :\n    ((beforeList ++ value :: suffix)[beforeList.length]?).getD fallback = value := by\n  induction beforeList with\n  | nil => rfl\n  | cons a l ih =>\n    simpa only [List.cons_append, List.length_cons, List.getElem?_cons_succ] using ih"
source = source.replace(anchor, lemma + '\n\n' + anchor)
for n in range(2, 7):
    equation = f'have hindex : ((paths negative)[{n}]?).getD [] = path{n} negative :='
    start = source.index(f'private theorem boundary{n} (')
    a = source.index('\n', start) + 1
    b = source.index('  rw [force', a)
    old = source[a:b]
    if ('  unfold boundaryTest' if n < 5 else equation) not in old:
        raise ValueError(f'expected original boundary projection {n}')
    before = ['[]','[⟨Tree.direction,1,1⟩]'] + [f'path{k} negative' for k in range(2,n)]
    after = [f'path{k} negative' for k in range(n+1,7)]
    application = ('\n    exact lookup_after_prefix [' + ', '.join(before) + ']\n' +
                   '      [' + ', '.join(after) + f'] (path{n} negative) []')
    source = source[:a] + '  ' + equation + ' by' + application + '\n  simp only [boundaryTest, hindex]\n' + source[b:]
path.write_text(source)
