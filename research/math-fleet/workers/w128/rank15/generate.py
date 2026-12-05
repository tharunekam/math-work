"""Encode the exported 15-bit rank and AP-witness table as kernel-readable literal chunks."""
from pathlib import Path
import hashlib

root=Path(__file__).resolve().parent
survey=root.parent/'adaptive/beyond48/survey'
rank=(survey/'rank15.bin').read_bytes()
witness=(survey/'rank15-witness.bin').read_bytes()
assert len(rank)==len(witness)==32768
assert hashlib.sha256(rank).hexdigest()=='4a933509aa471b61fcc666a902145db71d91c601ded771fc6beec41bfd81cfae'
assert hashlib.sha256(witness).hexdigest()=='0174b1bd4104312758f5f8ae6e52fb2f8676d8cc08099502573124183d136dc0'
width=256
chunks=[sum((r+16*c)<<(10*i) for i,(r,c) in enumerate(zip(rank[j:j+width],witness[j:j+width]))) for j in range(0,len(rank),width)]
def tree(lo,hi,indent):
    if hi==lo+1:return hex(chunks[lo])
    mid=(lo+hi)//2
    return f'if q < {mid} then\n'+indent+'  '+tree(lo,mid,indent+'  ')+'\n'+indent+'else\n'+indent+'  '+tree(mid,hi,indent+'  ')
out='''import RankCheck

namespace FourTermInterval.Rank15

/-- Each 10-bit entry packs a four-bit rank below a six-bit choice of progression. -/
private def chunk (q : Nat) : Nat :=
  '''+tree(0,len(chunks),'  ')+'''

private def entry (m : Nat) : Nat :=
  (chunk (m/256) >>> (10*(m%256))) % 1024

def rank (m : Nat) : Nat := entry m % 16

def witness (m : Nat) : Nat := entry m / 16

def block (lo len : Nat) : Bool :=
  (List.range' lo len).all (MaskRank.checkRow 15 rank witness)

theorem block_sound {lo len : Nat} (h : block lo len = true) {m : Nat}
    (hlo : lo ≤ m) (hhi : m < lo+len) : MaskRank.checkRow 15 rank witness m = true :=
  List.all_eq_true.mp h m (List.mem_range'_1.mpr ⟨hlo, hhi⟩)

end FourTermInterval.Rank15
'''
(root/'RankData.lean').write_text(out)

def branch(items,proof,indent,width):
    if len(items)==1:return [indent+proof(items[0])]
    mid=len(items)//2
    edge=items[mid]*width
    h=f'cut{edge}'
    left=branch(items[:mid],proof,indent+'  ',width)
    right=branch(items[mid:],proof,indent+'  ',width)
    left[0]=indent+'· '+left[0][len(indent)+2:]
    right[0]=indent+'· '+right[0][len(indent)+2:]
    return [indent+f'by_cases {h} : m < {edge}',*left,*right]

kernel_header='namespace FourTermInterval.Rank15\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n'
for group in range(16):
    ids=list(range(16*group,16*(group+1)))
    parts=['import RankData\n',kernel_header]
    for i in ids:
        parts.append(f'private theorem rowBlock{i} : block {128*i} 128 = true := by decide +kernel')
    if group>=6:
        subnames=[]
        declarations=parts[2:]
        for j in range(4):
            subname=f'RankPiece{group:02}{j}'
            subnames.append(subname)
            subparts=['import RankData\n',kernel_header,*[x.replace('private theorem','theorem') for x in declarations[4*j:4*j+4]],'end FourTermInterval.Rank15']
            (root/f'{subname}.lean').write_text('\n\n'.join(subparts)+'\n')
        parts=['\n'.join(f'import {s}' for s in subnames),kernel_header]
    name=f'group{group:02}'
    stmt=f'theorem {name} (m : Nat) (hlo : {2048*group} ≤ m) (hhi : m < {2048*(group+1)}) :\n    MaskRank.checkRow 15 rank witness m = true := by\n'
    stmt+='\n'.join(branch(ids,lambda i:f'exact block_sound rowBlock{i} (by omega) (by omega)','  ',128))
    parts+=[stmt,f'#print axioms {name}', 'end FourTermInterval.Rank15']
    (root/f'RankRows{group:02}.lean').write_text('\n\n'.join(parts)+'\n')
pieces=['\n'.join(f'import RankRows{g:02}' for g in range(16)),kernel_header]
check='theorem allRows (m : Nat) (hm : m < 32768) : MaskRank.checkRow 15 rank witness m = true := by\n'
check+='\n'.join(branch(list(range(16)),lambda i:f'exact group{i:02} m (by omega) (by omega)','  ',2048))
pieces+=[check,'''/-- Every progression-free subset of a fifteen-position availability mask
has size at most its lookup-table rank. -/
theorem upper {s : Nat → Bool} (m : Nat) (hm : m < 32768)
    (hf : Free s 15) (hc : ∀ i, i < 15 → s i = true → m.testBit i = true) :
    count s 0 15 ≤ rank m :=
  MaskRank.sound allRows m hm hf hc

#print axioms allRows
#print axioms upper

end FourTermInterval.Rank15''']
(root/'VerifiedRank15.lean').write_text('\n\n'.join(pieces)+'\n')
