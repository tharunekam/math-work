"""Check every assigned certificate and reject missing, failed or unexpected receipts."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('tree', type=Path)
    p.add_argument('lean', type=Path)
    p.add_argument('receipts', type=Path)
    p.add_argument('index', type=int)
    p.add_argument('shards', type=int)
    args = p.parse_args()
    if not 0 <= args.index < args.shards:
        p.error('shard index outside range')
    tree = json.loads((args.tree/'TREE.json').read_bytes())
    leaves = [n['id'] for n in tree['nodes'].values() if n['status'] == 'solved']
    if len(leaves) != 150 or len(set(leaves)) != 150:
        raise ValueError('Unexpected certificate forest')
    leaves.sort(key=lambda n: (-(args.tree/(n+'-core.lrat')).stat().st_size,n))
    selected = leaves[args.index::args.shards]
    args.receipts.mkdir(parents=True, exist_ok=True)
    command = [sys.executable, str(Path(__file__).with_name('replay_forest.py')),
               str(args.tree),str(args.lean),str(args.receipts)]
    for node in selected:
        command.extend(['--node',node])
    subprocess.run(command,check=True)
    for node in selected:
        rec=json.loads((args.receipts/(node+'.json')).read_text())
        if rec['node'] != node or rec['exit_code'] != 0 or rec['stderr'].strip():
            raise ValueError(f'{node} did not pass cleanly')
        if rec['stdout'].strip() != "'W40Leaf.unsat' depends on axioms: [propext, Classical.choice, Quot.sound]":
            raise ValueError(f'{node} axiom audit mismatch')
        for key, suffix in [('cnf_sha256','-core.cnf'), ('lrat_sha256','-core.lrat')]:
            if rec[key] != hashlib.sha256((args.tree/(node+suffix)).read_bytes()).hexdigest():
                raise ValueError(f'{node} stale receipt')
    print(f'Shard {args.index}: {len(selected)} pinned kernel refutations verified.')
if __name__ == '__main__':
    main()
