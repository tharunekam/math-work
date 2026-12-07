from pathlib import Path
import sys
source=Path(sys.argv[1]).read_text()
start=source.index('private def quadWords : Nat')
end=source.index('def indexClause ', start)
source=source[:start]+"private def binomialTable : Nat := 0x3e916c05b00e0012cb11e04e00d0011ef0dc04200c00114a0a503700b0010d207802d00a00107e05402400900104603801c00800102302301500700100f01400f00600100500a00a005001001004006004001000001003003001000000001002001000000000001001000000000000001\n\nprivate def orderedTuple : Nat → Nat → Nat → Nat\n  | 0, _, _ => 0\n  | n+1, k, rank =>\n    if k = 0 then 0 else\n      let count := (binomialTable >>> (12*(5*n + (k-1)))) % 4096\n      if rank < count then (14-n) + ((orderedTuple n (k-1) rank) <<< 4)\n      else orderedTuple n k (rank-count)\n\n"+source[end:]
source=source.replace('(quadWords >>> (16*((i-1)/10)))', '(orderedTuple 15 4 ((i-1)/10))').replace('(quintWords >>> (20*((i-13651)/2)))', '(orderedTuple 15 5 ((i-13651)/2))').replace('simp [literal, Nat.testBit_two_pow]', 'simp [literal]')
Path(sys.argv[2]).write_text(source)
print(len(source.encode()),sys.argv[2])
