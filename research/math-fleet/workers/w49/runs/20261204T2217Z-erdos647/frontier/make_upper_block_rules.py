"""Select small, complete prime-row subsets independently for each upper block."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
from verify_bits import make_rules


HERE = Path(__file__).resolve().parent
if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('block_rules', type=Path, help='Reusable block_rules.py from the lower certificate')
    opts = parser.parse_args()
    spec = importlib.util.spec_from_file_location('block_rules', opts.block_rules)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    raw = (HERE/'doubling-certificate.json').read_bytes()
    data = json.loads(raw)
    first = data['lower_exclusive']//data['wheel']+1
    last = data['upper_inclusive']//data['wheel']
    rules = make_rules(data)
    packet = {'W': data['wheel'], 'shifts': data['shifts'],
              'stages': [{'start_t': first, 'end_t': last, 'rule_primes': rules}]}
    [bitmaps] = helper.build(packet)
    sizes = [v.bit_count() for v in bitmaps]
    out = {'certificate_sha256': hashlib.sha256(raw).hexdigest(), 'width': helper.WIDTH,
           'first_multiplier': first, 'last_multiplier': last, 'rule_primes': rules,
           'unpruned_masks': len(rules)*len(sizes), 'retained_masks': sum(sizes),
           'max_masks_per_block': max(sizes), 'selection_bitmaps': bitmaps}
    (HERE/'upper-block-rules.json').write_text(json.dumps(out, separators=(',', ':'))+'\n')
    print(len(sizes), min(sizes), max(sizes), sum(sizes), len(rules)*len(sizes))
