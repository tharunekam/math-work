"""Check that the source-bound Boolean chunks connect to the declared root state."""
import argparse
import ast
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('source', type=Path)
source = parser.parse_args().source
text = source.read_text()
chunk_pattern = r'^namespace SevenHigh\.RealSiblings\.(P13C\d+)\n(.*?)^end SevenHigh\.RealSiblings\.\1\b'
blocks = re.findall(chunk_pattern, text, re.M | re.S)
checks = {}
joins = {}
positions = {}
for position, (name, body) in enumerate(blocks):
    if 'theorem checked ' in body:
        match = re.search(r'^theorem checked : SevenHighStrong\.sharpCheck (\[.*\]) (\d+) (\[[\d, ]+\]) (\d+) (tree\d+) = true := by decide \+kernel$', body, re.M)
        assert match is not None and name not in checks, name
        holes, fuel, chosen, cutoff, root = match.groups()
        state = tuple(ast.literal_eval(chosen)), int(cutoff)
        expected = [(tuple(xs), n) for xs, n in ast.literal_eval(holes)]
        nodes = {}
        for tree, branches in re.findall(r'^def (tree\d+) : SharpCert := \.node \d+ \d+ \[(.*)\]$', body, re.M):
            edges = re.findall(r'\((\d+), (tree\d+|\.cut)\)', branches)
            assert ', '.join(f'({p}, {c})' for p, c in edges) == branches, tree
            nodes[tree] = [(int(p), c) for p, c in edges]
        visited = Counter()
        cuts = []
        def walk(tree, state, remaining):
            assert remaining > 0
            visited[tree] += 1
            for p, child in nodes[tree]:
                child_state = (p,) + state[0], p + 1
                if child == '.cut':
                    cuts.append(child_state)
                else:
                    walk(child, child_state, remaining - 1)
        walk(root, state, int(fuel))
        assert set(visited) == set(nodes), name
        assert cuts == expected and len(cuts) == len(set(cuts)), name
        checks[name] = state, cuts, sum(visited.values()), len(nodes), match.groups()
    else:
        assert 'theorem excluded ' in body and name not in joins, name
        match = re.search(r'St P (\[[\d, ]+\]) \[3\] (\d+) → False := by', body)
        assert match is not None, name
        state = tuple(ast.literal_eval(match[1])), int(match[2])
        sound = re.search(r'refine SevenHighStrong\.sharpSound C (\[.*\]) \?_ (\d+) (\[[\d, ]+\]) (\d+) (tree\d+) checked$', body, re.M)
        assert sound is not None and sound.groups() == checks[name][4], name
        targets = re.findall(r'exact SevenHigh\.RealSiblings\.(P13C\d+)\.excluded C hs', body)
        assert state == checks[name][0] and all(t in positions for t in targets), name
        assert tuple(checks[t][0] for t in targets) == tuple(checks[name][1]), name
        joins[name] = targets
        positions[name] = position

assert set(joins) == set(checks)
assert checks['P13C0'][0] == ((13, 7, 5, 23, 137, 547), 14)
references = Counter(child for targets in joins.values() for child in targets)
assert references == Counter({name: 1 for name in joins if name != 'P13C0'})
print(json.dumps({'status': 'linked_source_structure_matches', 'source_sha256': sha256(source.read_bytes()).hexdigest(), 'root': 'P13C0', 'root_chosen': list(checks['P13C0'][0][0]), 'root_cutoff': 14, 'chunk_proofs': len(checks), 'matched_interchunk_cut_states': sum(references.values()), 'expanded_search_nodes': sum(x[2] for x in checks.values()), 'deduplicated_lean_tree_definitions': sum(x[3] for x in checks.values()), 'duplicate_incoming_edges': 0, 'unreachable_chunks': 0, 'kernel_verdict': None}, indent=2))
