"""Assemble the width-36 inherited-residue certificate and scoped API tests."""
from collections import Counter
from pathlib import Path
import gzip
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
OUTPUT = ROOT/'inherited'
TARGET = 'oeis-a325480.R1.H3.R2.H3.R1.H2'
REM = '[11,13,5,7,17,19,29,31]'
SOURCES = json.load(gzip.open(ROOT.parent/'audit-next-readonly/a325480-lean.gz'))
PARENT = SOURCES['parent']
REFERENCE = SOURCES['proof']

def segment(s, start, stop):
    a = s.index(start)
    b = s.index(stop, a+len(start))
    return s[a:b].rstrip()+'\n\n'

def reference_helpers():
    return ('namespace A325480Modular\n'
            'open private checkOwnerSeed ownerSeed ownerRemainder siftMask nextMaskStates stateMask\n'
            '  from OMAReductions.R_oeis_a325480_R1_H3_R2\n\nnamespace Cert\n\n'
            +segment(REFERENCE,'theorem siftMask_nil','/-- A state is finished')
            +segment(REFERENCE,'def offsets','theorem expand_sound')
            +segment(REFERENCE,'def chkKids','def deadIdx')
            +segment(REFERENCE,'theorem chkKids_sound','theorem deadIdx_done')
            +segment(REFERENCE,'def seedSt','def chkRange')
            +'end Cert\nend A325480Modular\n\n')

def arithmetic_declarations():
    out = segment(PARENT,'private def period (','private theorem unit_pow_test')
    out += segment(PARENT,'private def readRank','private def validRankTable')
    for n in (2,3,5,7,11,13,17,19,23,29,31,37):
        tail = PARENT[PARENT.index(f'private def tables{n} :'):]
        match = re.search(r'\n\s*\]\s*\n',tail)
        assert match
        out += tail[:match.end()]+'\n'
    out += segment(PARENT,'private def tablesFor','set_option maxRecDepth 1000000 in')
    out += segment(PARENT,'private def cachedTable','private theorem cachedTable_sound')
    out += segment(PARENT[PARENT.index('namespace A325480Modular'):],'private def divisorChoices :','private theorem factorization_over')
    out += segment(PARENT,'private def ownerRemainder','/-- Expose each fixed kernel check')
    return 'namespace A325480Modular\n'+out+'end A325480Modular\n\n'

def source_files():
    headers = ('import OMAReductions.R_oeis_a325480_R1_H3_R2_H3_R1\n\n'
               '-- Width-36 owner seeds 25 through 34. The modular arithmetic comes from\n'
               "-- @parton69. The offset and child-coverage lemmas adapt @adammcarter's\n"
               '-- accepted width-22 proof. Each token selects a subset of the current\n'
               '-- pivots. Every branch carries an upper bound for its possible residues.\n\n')
    anchor = (ROOT/'AnchorMaskCanonical.lean').read_text().removeprefix('import Init\n')
    bridge = (ROOT/'CanonicalAnchor.fragment').read_text()+'\n'+(ROOT/'InheritedTree.fragment').read_text()
    return headers, reference_helpers() + anchor +'\n'+ bridge

def read_rows():
    rows = {}
    with gzip.open(ROOT/'inherited-codes.tsv.gz','rt') as f:
        for line in f:
            i,j,size,s = line.rstrip('\n').split(' ')
            key = int(i),int(j)
            assert key not in rows and int(size)==len(s)
            rows[key]=s
    assert set(rows)=={(i,j) for i in range(25,35) for j in range(71)}
    assert sum(map(len,rows.values()))==116589
    return rows

def encode(row):
    return hex(sum(int(d,32) << (5*k) for k,d in enumerate(row)))

def combine(names):
    if len(names)==1:
        return names[0]
    m=len(names)//2
    return f'(span_append {combine(names[:m])} {combine(names[m:])})'

def owner_blocks(rows):
    lines = ['namespace A325480Modular.AnchorCertificate\n',
             f'private theorem order36 : ownerRemainder 36 = 23 :: {REM} := by decide\n']
    groups=[]
    for i in range(25,35):
        lo=0
        names=[]
        while lo<71:
            hi=lo+1
            count=len(rows[i,lo])
            while hi<71 and count+len(rows[i,hi])<=420:
                count+=len(rows[i,hi])
                hi+=1
            stream=''.join(rows[i,j] for j in range(lo,hi))
            code=encode(stream)
            name=f'span{i}_{lo}_{hi}'
            names.append(name)
            lines.extend(['set_option maxHeartbeats 0 in','set_option maxRecDepth 1000000 in',
                f'private theorem {name} : span 36 23 {REM} {i} {lo} {hi} :=',
                f'  span_of (c := {code}) (by decide +kernel)\n'])
            groups.append(dict(seed=i,lo=lo,hi=hi,nodes=count))
            lo=hi
        lines+= [f'private theorem seed{i} : checkOwnerSeed 36 {i} = true :=',
                  f'  finishSeed order36 {combine(names)}\n']
    lines+=['end A325480Modular.AnchorCertificate\n',
            'open A325480Modular.AnchorCertificate\n',
            'theorem OMA.solution : OMA.R_oeis_a325480_R1_H3_R2_H3_R1.H2 := by',
            '  intro i hi lo','  interval_cases i',
            '  exacts ['+', '.join(f'seed{i}' for i in range(25,35))+']\n']
    return '\n'.join(lines),groups

def main():
    header,structure=source_files()
    rows=read_rows()
    proof,groups=owner_blocks(rows)
    dest=OUTPUT/'proofs'/f'{TARGET}.lean'
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_text(header+structure+'\n'+proof)
    (OUTPUT/'groups.json').write_text(json.dumps(groups,separators=(',',':'))+'\n')
    # Re-read and match every token in the new Lean numerals to the original
    # independent arithmetic transcript. Include every empty offset.
    matches=re.findall(r'private theorem span(\d+)_(\d+)_(\d+) : span .*?\n  span_of \(c := (0x[0-9a-f]+)\)',dest.read_text())
    assert len(matches)==len(groups)
    seen=set()
    for i,lo,hi,c in matches:
        i,lo,hi=map(int,(i,lo,hi))
        v=int(c,16)
        for j in range(lo,hi):
            assert (i,j) not in seen
            seen.add((i,j))
            for digit in rows[i,j]:
                assert v%32==int(digit,32)
                v//=32
        assert v==0
    assert seen==set(rows)
    bare=re.sub(r'(?m)^open private [^\n]*(?:\n  [^\n]*)*\n','',structure)
    assert 'open private' not in bare
    # These checks use the identical arithmetic and the exact structural lemmas.
    # Only the large ancestor proof and its unused declarations are omitted.
    imports='import Mathlib.Data.Nat.Factorization.Basic\nimport Mathlib.Data.Nat.Log\nimport Mathlib.Data.Int.ModEq\n\n'
    api=imports+arithmetic_declarations()+bare
    (ROOT/'Owner36AnchorTrueAPI.lean').write_text(api+
        '\nnamespace A325480Modular.AnchorCertificate\n#print axioms finishSeed\nend A325480Modular.AnchorCertificate\n')
    # Preserve one numerically nonempty offset for an independent benchmark.
    i,j=min((k for k,s in rows.items() if s),key=lambda k:len(rows[k]))
    smoke=(f'namespace A325480Modular.AnchorCertificate\nset_option maxHeartbeats 0 in\n'
           f'set_option maxRecDepth 1000000 in\nprivate theorem closedOffset : span 36 23 {REM} {i} {j} {j+1} :=\n'
           f'  span_of (c := {encode(rows[i,j])}) (by decide +kernel)\n#print axioms closedOffset\nend A325480Modular.AnchorCertificate\n')
    (ROOT/'Owner36AnchorTrueSample.lean').write_text(api+'\n'+smoke)
    summary=dict(sha256=hashlib.sha256(dest.read_bytes()).hexdigest(),bytes=dest.stat().st_size,
                 groups=len(groups),offsets=len(seen),nodes=116589,largest_group=max(g['nodes']for g in groups),
                 smoke=dict(seed=i,j=j,nodes=len(rows[i,j])))
    (OUTPUT/'serialization.json').write_text(json.dumps(summary,indent=2)+'\n')
    print(summary)

if __name__=='__main__':
    main()
