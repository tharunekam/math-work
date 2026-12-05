"""Generate a fixed small binomial table and an unranker for lexicographic subsets of sixteen points."""
import math
from pathlib import Path
import sys
output=Path(sys.argv[1])
tables=[sum((math.comb(n,k) if k<=n else 0)<<(16*n) for n in range(17)) for k in range(7)]
tables_source='\n'.join('  | '+str(k)+' => '+hex(w) for k,w in enumerate(tables))
src='''import RuleOrdinal
namespace W40FastOrdinal

def table : Nat → Nat
'''+tables_source+'''
  | _ => 0

def lane (packed i : Nat) := (packed >>> (16*i)) % 65536
def spread : Nat := '''+hex(sum(1<<(16*i) for i in range(16)))+'''
def guards : Nat := spread <<< 15

/-- Decode the combinatorial number system, with all sixteen binomial thresholds compared at once. -/
def emit (last : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,r =>
    let bin := table (k+1)
    let active := ((r ||| 32768)*spread - (bin % (2^256))) &&& guards
    let point := active.log2 >>> 4
    (last-point) ||| (emit last k (r-lane bin point) <<< 4)

def combination (n p k i : Nat) := emit (p+n-1) k (lane (table k) n-1-i)
end W40FastOrdinal
'''
output.write_text(src)
