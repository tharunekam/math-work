"""Replay the embedded Lean certificate in the order and geometry of the immutable upstream H4."""
import argparse
import json
import re
from collections import Counter
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path


def parse_tree(text):
    tokens = iter(re.findall(r'\(|\)|\bn\b|\bl\b|\bz\b|0x[0-9a-fA-F]+|\b\d+\b', text))

    def node(level):
        tag = next(tokens)
        if tag == 'z':
            return [0] * 8 ** (level + 1)
        assert tag == '('
        tag = next(tokens)
        if tag == 'l':
            assert level == 0
            values = [int(next(tokens), 0) for _ in range(8)]
        else:
            assert tag == 'n' and level > 0
            values = [v for _ in range(8) for v in node(level - 1)]
        assert next(tokens) == ')'
        return values

    return node


def triple(a, b, c):
    assert 0 <= a < b < c < 16
    return comb(c, 3) + comb(b, 2) + a + 1


def old_clause(code, anchors):
    tag = code >> 24
    a, b, c, d, e, f = [(code >> j) & 15 for j in (20, 16, 12, 8, 4, 0)]
    if tag < 8:
        packet = [triple(*pts) for pts in combinations((a,b,c,d),3)]
        x,y,z = list(combinations(packet,3))[tag//2]
        sign = 1 if tag%2 else -1
        return {sign*x,-sign*y,sign*z}
    if tag in (8,9):
        p = [a,b,c,d,e] if tag==8 else [a,b,c,d,e,f]
        return {(1 if tag==9 else -1)*triple(*p[j:j+3]) for j in range(len(p)-2)}
    if tag==10:
        return {triple(a,e,f),triple(e,f,b),-triple(a,c,d),-triple(c,d,b)}
    if tag==11:
        return {triple(a,d,e),triple(d,e,f),triple(e,f,b),-triple(a,c,b)}
    points, sign = anchors[tag-12]
    return {sign*triple(*points)}


def words(x,width):
    while x:
        word=x%2**width
        assert word
        yield word
        x//=2**width


def rup(known, clause, hints):
    assignment={-lit for lit in clause}
    assert len(assignment)==len(clause)
    assert all(-lit not in assignment for lit in assignment)
    for pos, key in enumerate(hints):
        assert 0<=key<len(known)
        premise=known[key]
        assert not assignment.intersection(premise), (key,'satisfied')
        remaining=[lit for lit in premise if -lit not in assignment]
        if not remaining:
            assert pos+1==len(hints)
            return
        assert len(remaining)==1, (key,'nonunit')
        assignment.add(remaining[0])
    raise AssertionError('no conflict')


def main(source, parent):
    data=source.read_bytes()
    s=data.decode()
    target=source.stem
    namespace='OMA.R_'+target.rsplit('.',1)[0].replace('.','_')
    assert re.search(r'^theorem OMA.solution : '+re.escape(namespace)+r'\.H4 := by$',s,re.M)
    assert not re.search(r'\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac|extern)\b',s)
    statement=parent.read_text().split('def H4 : Prop :=',1)[1].split('joined 4 4 ∨ joined 5 3',1)[0]
    anchors=[((int(a),int(b),int(c)),1 if sign=='true' else -1) for a,b,c,sign in re.findall(r'g (\d+) (\d+) (\d+) = (true|false)',statement)]
    assert len(anchors)==10
    table = {name:parse_tree(text)(1 if name=='triPacked' else 3) for name,text in re.findall(r'private def (triPacked|originalTable|learnedTable|hintTable) : T8 := (.*)',s)}
    for a,b,c in combinations(range(16),3):
        idx=triple(a,b,c)-1
        assert table['triPacked'][idx//64] >> (12*(idx%64)) & 4095 == 256*a+16*b+c
    nbase, fuel=map(int,re.search(r'private abbrev batch := checkRows original learned hints (\d+) (\d+)',s).groups())
    batches=[(int(first),int(count)) for count,first in re.findall(r': batch (\d+) (\d+) = true := by decide \+kernel',s)]
    n=0
    for first,count in batches:
        assert first==n and count>0
        n+=count
    assert f'have hz : learned {n-1} = (0,0) := by decide +kernel' in s
    known=[old_clause(word,anchors) for word in table['originalTable'][:nbase]]
    used=Counter(word>>24 for word in table['originalTable'][:nbase])
    hints_count=0
    peak=0
    for j in range(n):
        lits = list(words(table['learnedTable'][j],11))
        assert len(lits)<=26
        assert all(1<=q//2<=560 for q in lits)
        clause={q//2 if q%2 else -(q//2) for q in lits}
        assert len(clause)==len(lits) and (bool(clause)==(j!=n-1))
        hints=[h-1 for h in words(table['hintTable'][j],14)]
        assert len(hints)<=fuel
        rup(known,clause,hints)
        peak=max(peak,len(hints))
        hints_count+=len(hints)
        known.append(clause)
    print(json.dumps(dict(target=target,source_sha256=sha256(data).hexdigest(),source_bytes=len(data),registered_anchors=len(anchors),coordinates=560,original_rows=nbase,rule_counts=dict(sorted(used.items())),kernel_blocks=len(batches),learned_rows=n,hints=hints_count,max_hints_per_row=peak,empty_final=not known[-1],replay='passed'),indent=2))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source',type=Path)
    parser.add_argument('parent',type=Path)
    args=parser.parse_args()
    main(args.source,args.parent)
