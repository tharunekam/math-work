"""Encode signed literals column-by-column, using narrow offsets within each page."""
from pathlib import Path
import argparse
import hashlib
from encode import inputs, emit_table

N=16

def sections(rows):
    vals=[w for (_,_,w),_ in rows]
    blocks=[]
    for start in range(0,len(vals),N):
        part=vals[start:start+N]
        offset=64
        word=0
        for k in range(4):
            vs=[(w>>(12*k))%4096 for w in part]
            base=min(vs)
            width=(max(vs)-base).bit_length()
            word|=(base+(width<<12))<<(16*k)
            for j,x in enumerate(vs):
                word|=(x-base)<<(offset+j*width)
            offset+=N*width
        blocks.append(word)
    return blocks

def decode(block,j):
    w=0
    pos=64
    for k in range(4):
        x=(block>>(16*k))%65536
        base,bits=x%4096,x//4096
        w|=(base+((block>>(pos+bits*j))%(1<<bits)))<<(12*k)
        pos+=N*bits
    return w

def module(rows):
    blocks=sections(rows)
    assert [decode(blocks[i//N],i%N) for i in range(len(rows))]==[w for (_,_,w),_ in rows]
    names=[]; out=[]
    for i in range(0,len(blocks),16):
        name='r'+str(i//16);names.append(name)
        out.append('private def '+name+' : Array Nat := #['+','.join(hex(w) for w in blocks[i:i+16])+']')
    out.append('private def groups : Array (Array Nat) := #['+','.join(names)+']')
    code='import Init\nnamespace W40CompactData\n'+'\n'.join(out)+'''
private def extract (block width pos : Nat) := (block >>> pos) &&& (2^width-1)
private def rowSlot (word field lane start : Nat) :=
  let base := extract word 12 (16*field)
  let width := extract word 4 (16*field+12)
  (base + extract word width (start+width*lane), start+16*width)
def wire (i : Nat) : Nat :=
  let pg := groups[i/256]?.getD #[]
  let word := pg[(i/16)%16]?.getD 0
  let lane := i%16
  let u := rowSlot word 0 lane 64
  let v := rowSlot word 1 lane u.2
  let w := rowSlot word 2 lane v.2
  let z := rowSlot word 3 lane w.2
  u.1 ||| (v.1 <<< 12) ||| (w.1 <<< 24) ||| (z.1 <<< 36)
'''
    code+=emit_table('cases',[m for _,m in rows],4)+'''
def member (i n : Nat) :=
  let pg := cases[i/192]?.getD #[]
  let block := pg[(i/12)%16]?.getD 0
  block.testBit (4*(i%12)+n)
'''
    return code+f'def count := {len(rows)}\nend W40CompactData\n'

if __name__=='__main__':
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('source',type=Path)
    args=a.parse_args(); rows,_=inputs()
    src=module(rows); args.source.write_text(src)
    print(len(src.encode()),hashlib.sha256(src.encode()).hexdigest())
