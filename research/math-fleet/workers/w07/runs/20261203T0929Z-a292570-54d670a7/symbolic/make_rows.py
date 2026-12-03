from pathlib import Path
import json

here = Path(__file__).resolve().parent
rows = json.loads((here.parent / 'generator/decoded.json').read_text())
packed = []
for code, digits, cin, cout, final, allowed in rows:
    word = sum(d << (4*a) for a, d in enumerate(digits))
    val = word + (cin << 40) + (final << 50)
    assert val < 2**51
    packed.append(val)
n = len(packed)
lines = ['namespace A292570', '', 'private def rowWordBlock : ℕ → ℕ']
for start in range(0, n, 32):
    block = sum(x << (51*k) for k, x in enumerate(packed[start:start+32]))
    lines.append(f'  | {start//32} => 0x{block:x}')
lines.extend(['  | _ => 0', '', '''def actualRow (i : ℕ) : Row :=
  let w := rowWordBlock (i / 32) >>> (51 * (i % 32))
  ⟨w % 1099511627776, (w >>> 40) % 1024, (w >>> 50) % 2⟩

private def rowsRange (start count : ℕ) : Bool :=
  (List.range' start count).all fun i => rowOK (actualRow i) actualMasks i

private theorem rowsRange_get (i start count : ℕ) (ha : start ≤ i)
    (hb : i < start + count) (h : rowsRange start count = true) :
    rowOK (actualRow i) actualMasks i = true := by
  apply List.all_eq_true.mp h i
  rw [List.mem_range']
  exact ⟨i - start, by omega, by omega⟩

private theorem actualStartBound (a : ℕ) (ha : a < 10) : actualMasks.start a < 2^1784 := by
  interval_cases a <;> decide +kernel
'''])
(here/'RowData.part').write_text('\n'.join(lines)+'\nend A292570\n')

lines = ['namespace A292570', '']
for start in range(0,n,32):
    count=min(n-start,32)
    lines.extend([f'private theorem rb{start} : rowsRange {start} {count} = true := by decide +kernel', ''])
lines.extend(['private theorem actualRowsChecked (i : ℕ) (hi : i < 1784) :',
              '    rowOK (actualRow i) actualMasks i = true := by'])
def rec(a,b,indent):
    if b==a+1:
        start=32*a
        lines.append(indent+f'exact rowsRange_get i {start} {min(n-start,32)} (by omega) (by omega) rb{start}')
    else:
        m=(a+b)//2
        lines.append(indent+f'by_cases h{32*m} : i < {32*m}')
        lines.append(indent+'·')
        rec(a,m,indent+'  ')
        lines.append(indent+'·')
        rec(m,b,indent+'  ')
rec(0,(n+31)//32,'  ')
lines.extend(['', '''theorem solution_of_cover (covered : Covers actualMasks) : OMA.R_oeis_a292570_R1.H1 :=
  from_cover actualMasks actualRow 1784 actualStartBound actualRowsChecked covered

end A292570'''])
(here/'RowChecks.part').write_text('\n'.join(lines)+'\n')
