"""Encode the reached hints that differ from the fallback in a random-access bitmap table."""

import json
from pathlib import Path

folder = Path(__file__).resolve().parent
data = (folder / 'retained-hints.bin').read_bytes()
blocks = []
for start in range(0, len(data), 128):
    group = data[start:start+128]
    mask = sum((value != 0) << i for i, value in enumerate(group))
    packed = int.from_bytes(bytes(value for value in group if value), 'little')
    blocks.append(mask + (packed << 128))

M1 = int('55'*16,16)
M2 = int('33'*16,16)
M4 = int('0f'*16,16)
ONES = int('01'*16,16)


def count(x):
    x = x-((x>>1)&M1)
    x = (x&M2)+((x>>2)&M2)
    x = (x+(x>>4))&M4
    return ((x*ONES)>>120)%256


for i, expected in enumerate(data):
    chunk = blocks[i//128]
    bit = i%128
    if (chunk>>bit)&1:
        rank = count(chunk%2**bit)
        assert rank == (chunk%2**bit).bit_count()
        actual = (chunk>>(128+8*rank))%256
    else:
        actual = 0
    assert actual == expected

declaration = ('private def splitHints : Array Nat := #[\n  '
               + ',\n  '.join(hex(value) for value in blocks) + ']\n\n'
               + f'''private def hintRank128 (x : Nat) : Nat :=
  let x := x - ((x >>> 1) &&& {hex(M1)})
  let x := (x &&& {hex(M2)}) + ((x >>> 2) &&& {hex(M2)})
  let x := (x + (x >>> 4)) &&& {hex(M4)}
  ((x * {hex(ONES)}) >>> 120) % 256

private def splitHint (i : Nat) : Nat :=
  if 131072 ≤ i then 0 else
    let chunk := splitHints[i/128]?.getD 0
    let bit := i%128
    if !chunk.testBit bit then 0 else
      let rank := hintRank128 (chunk % (1 <<< bit))
      (chunk >>> (128 + 8*rank)) % 256

''')
source = (folder / 'KernelTerminal82.lean').read_text()
a = source.index('private def splitHints')
b = source.index('private def fallback', a)
(folder / 'CompressedSplitHints.lean.inc').write_text(declaration)
(folder / 'KernelTerminal82Compact.lean').write_text(source[:a] + declaration + source[b:])
summary = {'input_entries': len(data), 'stored_points': sum(v!=0 for v in data),
           'blocks': len(blocks), 'old_lookup_source_bytes': len(source[a:b].encode()),
           'new_lookup_source_bytes': len(declaration.encode()), 'exhaustive_indices_checked': len(data)}
(folder/'compressed-summary.json').write_text(json.dumps(summary, indent=2)+'\n')
print(json.dumps(summary))
