"""Drop-in pure Lean opcode decoder + independently round-tripped producer.

Pass PACKED_PREFIX and encode_prefix to emit_slices. The encoded natural is
only proposed data: the existing checkPlan_sound theorem validates whatever
list the kernel actually decodes, so no decoder correctness axiom or external
certificate is required. Shortening names is scoped to generated proof code.
"""
from assemble_grouped_candidate import PACKED
import re

START=PACKED.index('/-- Zero occupies')
END=PACKED.index('/-- Compact notation')
PACKED_PREFIX=PACKED[:START]+'''/-- Low-bit prefix code. Zero: one bit; one: two bits. A branch with
    opcode 2 through 8 uses five bits. Other opcodes carry five literal bits
    after the all-ones escape. The count retains trailing zero opcodes. -/
private def decodeOpcodes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, x =>
    if x % 2 = 0 then 0 :: decodeOpcodes n (x / 2)
    else if x % 4 = 1 then 1 :: decodeOpcodes n (x / 4)
    else if x % 32 = 31 then (x / 32 % 32) :: decodeOpcodes n (x / 1024)
    else (2 + x / 4 % 8) :: decodeOpcodes n (x / 32)

'''+PACKED[END:]

def encode_prefix(ops):
    data=0
    for op in reversed(ops):
        if op==0:data*=2
        elif op==1:data=4*data+1
        elif 2<=op<=8:data=32*data+4*(op-2)+3
        elif 9<=op<32:data=1024*data+32*op+31
        else:raise ValueError(f'Unsupported opcode {op}')
    x=data
    for wanted in ops:
        if x%2==0:got,x=0,x//2
        elif x%4==1:got,x=1,x//4
        elif x%32==31:got,x=(x//32)%32,x//1024
        else:got,x=2+(x//4)%8,x//32
        if got!=wanted:raise ValueError('prefix round trip mismatch')
    assert x==0
    return data

# Pure alpha-renaming for the generated ForestChunks namespace only. No public
# target, imported constant, Lean keyword, or tactic is renamed.
SHORT={'verifyGroup':'vg','verifySplit':'vs','singleton':'sg','join':'jn','siblings':'ss','childVector':'cv'}
def shorten_private_names(body):
    return re.sub(r'(?<![.\w])(?:'+ '|'.join(map(re.escape,SHORT)) +r')(?!\w)',lambda m:SHORT[m[0]],body)
