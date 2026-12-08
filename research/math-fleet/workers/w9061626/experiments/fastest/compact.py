"""Build the fastest-pivot width-36 candidate with generic interval composition."""
from collections import Counter
import gzip
import hashlib
import heapq
import itertools
import json
from pathlib import Path

ROOT=Path(__file__).resolve().parent
COF="""
namespace A325480Modular.Cert

private abbrev Covered (i lo hi : Nat) : Prop :=
  Cov 36 23 [11,13,5,7,17,19,29,31] i lo hi

private def checkParts (test : Nat → Nat → Nat → Nat → Bool) (i hi : Nat) :
    List (Nat × Nat) → Nat → Bool
  | [], lo => lo == hi
  | (next, code) :: parts, lo =>
      test i lo next code && checkParts test i hi parts next

private theorem chainSound {test : Nat → Nat → Nat → Nat → Bool} {P : Nat → Nat → Nat → Prop}
    (empty : ∀ i k, P i k k)
    (one : ∀ {i a b c}, test i a b c = true → P i a b)
    (append : ∀ {i a b c}, P i a b → P i b c → P i a c)
    (i hi : Nat) (parts : List (Nat × Nat)) (lo : Nat)
    (h : checkParts test i hi parts lo = true) : P i lo hi := by
  induction parts generalizing lo with
  | nil =>
    have heq : lo = hi := by simpa [checkParts] using h
    exact heq ▸ empty i lo
  | cons part parts ih =>
    obtain ⟨next,code⟩ := part
    change (test i lo next code && checkParts test i hi parts next) = true at h
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
    exact append (one first) (ih next rest)

private theorem partsCover (i hi : Nat) (parts : List (Nat × Nat)) (lo : Nat)
    (h : checkParts C36 i hi parts lo = true) : Covered i lo hi :=
  chainSound (P := Covered) (fun _ _ _ lower upper => by omega)
    (fun one => Cov.of one) (fun left right => left.app right) i hi parts lo h

"""

def huffman(frequencies):
    serial=itertools.count()
    heap=[(n,next(serial),d) for d,n in sorted(frequencies.items())]
    heapq.heapify(heap)
    while len(heap)>1:
        na,_,a=heapq.heappop(heap)
        nb,_,b=heapq.heappop(heap)
        heapq.heappush(heap,(na+nb,next(serial),(a,b)))
    return heap[0][2]


def decoder(tree):
    codes={}
    def walk(node,depth,prefix):
        if isinstance(node,int):
            codes[node]=(prefix,depth)
            return f"({node},c/{1<<depth})"
        a=walk(node[0],depth+1,prefix)
        b=walk(node[1],depth+1,prefix+(1<<depth))
        return f"(if c % {2<<depth} < {1<<depth} then {a} else {b})"
    expr=walk(tree,0,0)
    return codes, ("def nextChoice (c : Nat) : Nat × Nat :=\n  "+expr+
            "\n\ndef choice (c : Nat) : Nat := (nextChoice c).1"+
            "\n\ndef advance (c : Nat) : Nat := (nextChoice c).2\n\n")


def pack(digits,codes):
    bits=0
    z=0
    for d in digits:
        value,width=codes[int(d)]
        z |= value<<bits
        bits+=width
    return hex(z),bits


def join(names):
    if len(names)==1:return names[0]
    m=len(names)//2
    return "("+join(names[:m])+".app "+join(names[m:])+")"


def main():
    rows={}
    with gzip.open(ROOT/'pivot-cost-model.tsv.gz','rt') as f:
        for l in f:
            i,j,k,s=l.split()
            rows[int(i),int(j)]=s[::-1] if int(k) else ''
            assert len(rows[int(i),int(j)])==int(k)
    assert set(rows)=={(i,j) for i in range(25,35) for j in range(71)}
    freq=Counter(int(d) for row in rows.values() for d in row)
    tree=huffman(freq);codes,lean=decoder(tree)
    src,=(ROOT/'compact-alternative'/'proofs').glob('*.lean')
    template=src.read_text()
    first=template.index('def choice (c : Nat)')
    last=template.index('def chkNode',first)
    template=template[:first]+lean+template[last:]
    base=template[:template.index('set_option maxHeartbeats 0 in\nprivate theorem owner_')]
    base=base.replace('-- pivot trees below were computed for this exact range.',
        '-- pivot trees below were computed for this exact range. Each selects a low-cost valid rejection.')
    prelude=base+COF
    groups=json.loads((ROOT/'groups.json').read_bytes())
    parts=[]
    totalbits=0
    bundles=0
    for i in range(25,35):
        sub=[g for g in groups if g['i']==i]
        names=[]
        for start in range(0,len(sub),4):
            piece=sub[start:start+4]
            lo,hi=piece[0]['lo'],piece[-1]['hi']
            entries=[]
            for g in piece:
                digits=''.join(rows[i,j] for j in range(g['lo'],g['hi']))
                encoded,bits=pack(digits,codes)
                totalbits+=bits
                entries.append(f'({g["hi"]},{encoded})')
            name=f'block_{i}_{lo}'
            parts.append(f'set_option maxHeartbeats 0 in\nprivate theorem {name} : Covered {i} {lo} {hi} :=\n  partsCover {i} {hi} [{", ".join(entries)}] {lo} (by decide +kernel)\n')
            names.append(name);bundles+=1
        parts.append(f'private theorem seed_{i} : A325480Modular.checkOwnerSeed 36 {i} = true :=\n  Cov.seed r36 {join(names)}\n')
    parts += ['end A325480Modular.Cert\n',
      'theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by\n  intro i upper lower\n  interval_cases i\n  exacts ['+', '.join(f'A325480Modular.Cert.seed_{i}' for i in range(25,35))+']']
    out=(prelude+'\n'.join(parts)+'\n').encode()
    assert len(out)<524288,len(out)
    file=ROOT/'fastest'/'proofs'/src.name
    file.parent.mkdir(parents=True,exist_ok=True)
    file.write_bytes(out)
    report=dict(proof_bytes=len(out),sha256=hashlib.sha256(out).hexdigest(),bits=totalbits,subranges=len(groups),bundles=bundles,frequencies=dict(sorted(freq.items())),huffman_tree=tree,source_archive_sha256=hashlib.sha256((ROOT/'pivot-cost-model.tsv.gz').read_bytes()).hexdigest(),bridge_source_sha256=hashlib.sha256(src.read_bytes()).hexdigest())
    (ROOT/'fastest'/'assembly.json').write_text(json.dumps(report,indent=2)+'\n')
    print(len(out),report['sha256'],bundles,totalbits)
if __name__=='__main__':main()
