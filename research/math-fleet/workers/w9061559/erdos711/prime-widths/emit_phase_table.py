"""Emit proved numeric masks for all 17 prime rows so later certificates share them."""
from pathlib import Path
import sys

PRIMES = (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59)


def code():
    lines = ['prelude', 'import PrimeBitSlots', 'namespace PrimeWidth.PhaseTable',
             'open PrimeWidth.BitSlots','set_option maxRecDepth 16000',
             'set_option maxHeartbeats 0','']
    for p in PRIMES:
        masks = [sum(1 << y for y in range(111) if (y+r) % p == 0) for r in range(p)]
        for r, m in enumerate(masks):
            lines.append(f'private theorem bit{p}x{r} : phase 111 {p} {r} = {m} := by rfl')
        lines.append(f'def row{p} : List Nat := ['+', '.join(map(str,masks))+']')
        lines.append(f'private theorem row{p}_eq : allowed 111 {p} = row{p} := by')
        lines.append('  change ['+', '.join(f'phase 111 {p} {r}' for r in range(p))+f'] = row{p}')
        lines.append('  simp only [row'+str(p)+', '+', '.join(f'bit{p}x{r}' for r in range(p))+']')
    lines.extend(['def primes : List Nat := ['+', '.join(map(str,PRIMES))+']',
                  'def table : List (List Nat) := ['+', '.join(f'row{p}' for p in PRIMES)+']',
                  'theorem exact_rows : primes.map (allowed 111) = table := by',
                  '  change ['+', '.join(f'allowed 111 {p}' for p in PRIMES)+'] = table',
                  '  simp only [table, '+', '.join(f'row{p}_eq' for p in PRIMES)+']',
                  '#print axioms exact_rows','end PrimeWidth.PhaseTable',''])
    return '\n'.join(lines)


if __name__ == '__main__':
    Path(sys.argv[1]).write_text(code())
