"""Expose the surviving coloring already proved inside the pinned 1961 alteration formalization."""
import argparse
import hashlib
from pathlib import Path

SOURCE = '1f8a9fc49f7d597c52ecdadfb27a67c4fb822468a71ac851c99b988f33162777'
OUTPUT = '062dbd3324380d9e67cf5b65c8eeed21e5b884e8d04515411a066df26f80e8b3'

def main(external: Path, target: Path):
    data = (external / 'ProbMethodCombinatorics/Ramsey.lean').read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE:
        raise ValueError('Unexpected upstream coloring theorem')
    source = data.decode().split('theorem lt_ramseyNumber_of_alteration', 1)[1]
    body = source.split('  have main : ', 1)[1].split('  obtain ⟨c, hsymm, hc⟩ := main', 1)[0]
    body = body.replace('\n    ', '\n  ')
    header = """module
public import ErdosFirstMomentExternal

@[expose] public section

namespace ProbMethodCombinatorics

open Finset

/-- The explicit surviving coloring in the published formalization of the Erdős 1961 alteration. -/
theorem exists_coloring_by_alteration (m n k : ℕ) (hk : 2 ≤ k) (hmn : m ≤ n)
    (h : 2 * n.choose k ≤ (n - m) * 2 ^ k.choose 2) : """
    end = '\nend ProbMethodCombinatorics\n\n#print axioms ProbMethodCombinatorics.exists_coloring_by_alteration\n'
    out = (header + body + end).encode()
    if hashlib.sha256(out).hexdigest() != OUTPUT:
        raise ValueError('Unexpected projected proof bytes')
    target.write_bytes(out)

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('external', type=Path)
    parser.add_argument('target', type=Path)
    opts = parser.parse_args()
    main(opts.external, opts.target)
