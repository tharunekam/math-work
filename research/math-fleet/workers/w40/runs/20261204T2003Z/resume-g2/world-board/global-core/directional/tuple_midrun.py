"""Compile a fixed three-level record board against the same genuine mid-run state as the binary trie."""
from pathlib import Path
import argparse,lzma
p=argparse.ArgumentParser(description=__doc__);p.add_argument('masks',type=Path);p.add_argument('out',type=Path);a=p.parse_args();v=[int(s,16) for s in lzma.decompress(a.masks.read_bytes()).decode().splitlines()];v += [0]*(4096-len(v))
orig=(a.out/'Paged.lean').read_text();footer=orig[orig.index('def intersect'):].replace('end W40Paged','end W40Tuple')
n=16;ls=[f'x{i}' for i in range(n)];vs=' '.join(ls)
s=['import Mid','namespace W40Tuple','open W40PackedBoard W40Joint','inductive Page (α : Type) where','  | mk : '+' → '.join(['α']*n+['Page α'])]
def dispatch(values):
    def f(xs,bit):
        if len(xs)==1:return xs[0]
        half=len(xs)//2
        return '(if i.testBit '+str(bit)+' then '+f(xs[half:],bit-1)+' else '+f(xs[:half],bit-1)+')'
    return f(values,3)
s+=['def readPage {α : Type} (i : Nat) : Page α → α := fun','  | .mk '+vs+' => '+dispatch(ls),
    'def writePage {α : Type} (i : Nat) (v : α) : Page α → Page α := fun','  | .mk '+vs+' => '+dispatch(['(.mk '+' '.join('v' if k==i else x for k,x in enumerate(ls))+')' for i in range(n)]),
    'abbrev Grid := Page (Page (Page Nat))']
for i in range(256):s.append(f'private def p{i} : Page Nat := .mk '+' '.join(map(hex,v[i*16:i*16+16])))
for i in range(16):s.append(f'private def group{i} : Page (Page Nat) := .mk '+' '.join(f'p{i*16+k}' for k in range(16)))
s+=['def board : Grid := .mk '+' '.join(f'group{i}' for i in range(16)),'''
def get (b : Grid) (i : Nat) :=
  if i<4096 then readPage i (readPage (i>>>4) (readPage (i>>>8) b)) else 0

def put (b : Grid) (i bits : Nat) : Grid :=
  if bits = 0 || 4096 ≤ i then b else
    let group := readPage (i>>>8) b
    let page := readPage (i>>>4) group
    let old := readPage i page
    let v := old ||| bits
    if old = v then b else
      writePage (i>>>8) (writePage (i>>>4) (writePage i v page) group) b
''',footer]
(a.out/'Tuple.lean').write_text('\n'.join(s)+'\n')
for n in ('0','128','512'):
    old=(a.out/f'Paged{n}.lean').read_text()
    (a.out/f'Tuple{n}.lean').write_text(old.replace('Paged','Tuple'))
