"""Assemble the stronger graph theorem from W243's 98-row graph semantics and 444-row literals."""
import argparse
from hashlib import sha1, sha256
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('bridge', type=Path, help='W243 bounded triangle source at Git blob 83dfec4461cba4cf0695d64d175070532eafb3f4')
parser.add_argument('rows', type=Path, help='single-vertex-16/Rows.lean.inc from b8e98703e55e15b958897fb3e72fff6d610495d1')
parser.add_argument('out', type=Path)
a = parser.parse_args()
bridge = a.bridge.read_bytes()
if sha1(b'blob ' + str(len(bridge)).encode() + b'\0' + bridge).hexdigest() != '83dfec4461cba4cf0695d64d175070532eafb3f4':
    raise ValueError('W243 graph-bridge input changed')
rows = a.rows.read_bytes()
if sha256(rows).hexdigest() != '5041b08e20213ad39d746d3ec41385c806c9754aa90c59929df756f0d55b695a':
    raise ValueError('W243 recorded singleton literal table changed')
s = bridge.decode()
s = s[s.index('import Mathlib'):s.index('theorem complete (')]
s = s.replace('Finite graph-growth semantics for the Erdős 64 triangle case through order sixteen.',
    'A 444-state graph-growth proof for nonempty graphs through order sixteen.\n'
    'The search starts at one vertex and uses the degree lower bound at each pivot.')
s = s[:s.index('/-- The triangle supplies')] + s[s.index('theorem realize_growth '):]
s = s.replace('namespace W243\n','namespace W243Singleton\n').replace('end W243\n','end W243Singleton\n')
if 'OMA.' in s: raise ValueError('Unexpected dependency on a canonical solution statement')
root, total = 443, 444
s += rows.decode() + '\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n\n'
for i in range(total):
    s += f'private theorem verified{i} : quotientOK certificateDB {i} = true := by decide +kernel\n'
s += f'\nprivate theorem verifiedRows (i : Fin {total}) : quotientOK certificateDB i = true := by\n  fin_cases i\n'
for i in range(total):
    s += f'  · exact verified{i}\n'
s += '''
/-- Every nonempty square-free finite graph of minimum degree at least three on
at most sixteen vertices contains an eight-cycle. An explicit vertex supplies a seed. -/
theorem degree_three_small_order_has_eight_cycle {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (a : V)
    (minimum : ∀ v, 3 ≤ G.degree v) (limit : Fintype.card V ≤ 16)
    (noFour : ¬ cycleGraph 4 ⊑ G) : cycleGraph 8 ⊑ G := by
  by_contra noEight
  have order : (certificateDB 443).order = 1 := by decide +kernel
  have edges : (certificateDB 443).edges = [] := by decide +kernel
  have seed : Realizes G [a] a (certificateDB 443).order (certificateDB 443).edges := by
    rw [order, edges]
    exact ⟨rfl, by simp, fun _ h => False.elim (List.not_mem_nil h)⟩
  exact quotient_sound G minimum limit noFour noEight certificateDB 444 verifiedRows
    a 443 (by decide) [a] seed

end W243Singleton
'''
a.out.write_text(s)
print(f'{len(s.encode())} bytes; sha256 {sha256(s.encode()).hexdigest()}')
