"""Extract one authenticated C77 JSONL row and independently reconstruct its free slots."""
import argparse,json
from three_bridge import frozen_seed, SEED_PATH, derive_slots,pole_table
p=argparse.ArgumentParser(description=__doc__);p.add_argument('index',type=int);args=p.parse_args()
frozen_seed()  # Verifies the entire source file against the pinned Git object.
row=json.loads(SEED_PATH.read_bytes().splitlines()[args.index]);assert row['cycles']==0 and row['C']==77
assert not pole_table(row['edges']);outs,ins=derive_slots(row)
print(row['C'],len(outs),len(ins),len(row['edges']))
print(*outs);print(*ins)
for edge in row['edges']:print(*edge)
