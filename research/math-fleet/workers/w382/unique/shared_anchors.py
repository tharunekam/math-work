"""Cover dense parity fibers by selected subsets with a common conditional upper bound."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess

def positions(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit

def mixed_word(even, odd):
    return sum(1 << (2*i) for i in positions(even)) | sum(1 << (2*i+1) for i in positions(odd))

def free(word, width):
    return not any(word & (word >> d) & (word >> (2*d)) & (word >> (3*d)) for d in range(1, (width-1)//3+1))

def check_batch(engine, words):
    raw = ''.join(f'{word}\n' for word in words)
    result = subprocess.run([str(engine), '18'], text=True, input=raw, capture_output=True, check=True)
    for query, line in zip(words, result.stdout.splitlines(), strict=True):
        even, exists, witness, nodes = map(int, line.split())
        assert even == query and exists in (0,1) and nodes > 0
        if exists:
            assert witness.bit_count() == 18 and free(mixed_word(even, witness), 90)
        yield even, exists, nodes

def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--catalogue', type=Path, required=True)
    cli.add_argument('--engine', type=Path, required=True)
    cli.add_argument('--out', type=Path, required=True)
    args = cli.parse_args()
    words = sorted(map(int, args.catalogue.read_text().split()))
    assert len(words) == len(set(words)) == 2892 and all(w.bit_count()==23 and free(w,45) for w in words)
    candidates = Counter()
    for i, a in enumerate(words):
        for j in range(i):
            common = a & words[j]
            if common.bit_count() >= 15:
                candidates[common] += 1
    # Repeated small intersections identify clusters of dense masks.
    # Full words guarantee coverage if a fiber has no successful proper submask.
    search = words + [w for w,n in candidates.items() if w.bit_count()>=17 or n>=3]
    columns = [sum(1 << j for j,w in enumerate(words) if w>>i&1) for i in range(45)]
    full = (1<<len(words))-1
    def coverage(anchor):
        result = full
        for i in positions(anchor):
            result &= columns[i]
        return result
    passed = {}
    counts = Counter()
    total_nodes = 0
    for i in range(0,len(search),2048):
        for e, exists, nodes in check_batch(args.engine, search[i:i+2048]):
            counts[e.bit_count(), exists] += 1
            total_nodes += nodes
            if not exists:
                support = coverage(e)
                # Every member of the support has at least these fixed even positions.
                assert support
                passed[e] = support
    remaining = full
    selected = []
    while remaining:
        best = max(passed, key=lambda a: ((passed[a]&remaining).bit_count(), -a.bit_count(), passed[a].bit_count(), -a))
        support = passed[best]
        new = support & remaining
        assert new
        selected.append({'even_anchor':best, 'points':best.bit_count(), 'support':support.bit_count(), 'new':new.bit_count()})
        remaining ^= new
        del passed[best]
    for anchor in selected:
        actual = sum(w & anchor['even_anchor'] == anchor['even_anchor'] for w in words)
        assert actual == anchor['support']
    assert all(any(a['even_anchor'] & w == a['even_anchor'] for a in selected) for w in words)
    report={'catalogue_sha256':sha256(args.catalogue.read_bytes()).hexdigest(), 'question':'Can 18 odd points occur with all even anchor bits selected?', 'catalogued_fibers':len(words), 'candidate_count':len(search), 'solver_nodes':total_nodes, 'counts':{f'{size}/{status}':n for (size,status),n in sorted(counts.items())}, 'anchors':selected, 'selected_count':len(selected), 'largest_support':max(r['support'] for r in selected), 'min_points':min(r['points'] for r in selected), 'formal_status':'native computation; no Lean certificate in this report'}
    args.out.write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('anchors','counts')},indent=2))

if __name__=='__main__':
    main()
