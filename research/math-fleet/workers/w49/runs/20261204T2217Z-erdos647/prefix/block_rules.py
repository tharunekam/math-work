"""Prune the already certified stage rule lists to one bitmap per 65536-t block."""
from pathlib import Path
import json
import hashlib

HERE = Path(__file__).parent
WIDTH = 65536

def build(packet):
    w = packet['W']
    output = []
    for s in packet['stages']:
        first, last = s['start_t'], s['end_t']
        rules = s['rule_primes']
        width = min(WIDTH,last-first+1)
        templates = []
        for p in rules:
            m = sum(1<<r for r in {k * pow(w,-1,p) % p for k in packet['shifts'] if (k*p)**2+k<w*first})
            span = p
            while span < p+width:
                m |= m <<span
                span *= 2
            templates.append(m)
        bitmap_rows = []
        for start in range(first,last+1,WIDTH):
            length = min(WIDTH,last-start+1)
            missing = (1<<length)-1
            rows = [(v>>(start%p)) & missing for p,v in zip(rules,templates)]
            chosen = 0
            for i,r in enumerate(rows):
                if r & missing:
                    chosen |= 1<<i
                    missing &= ~r
            assert missing == 0
            # Remove a selected row when all its bits still cover with the others.
            # Using per-position multiplicity avoids a new cover computation for every trial.
            once, twice = 0, 0
            for i in range(len(rows)):
                if (chosen >> i) & 1:
                    twice |= once & rows[i]
                    once |= rows[i]
            essential = once & ~twice
            for i in reversed(range(len(rows))):
                if (chosen>>i)&1 and not (essential & rows[i]):
                    remainder = 0
                    for j,r in enumerate(rows):
                        if i != j and (chosen>>j)&1:
                            remainder |= r
                    if remainder == (1<<length)-1:
                        chosen ^= 1<<i
            cert = 0
            for i,r in enumerate(rows):
                if (chosen >> i) & 1:
                    cert |= r
            assert cert == (1<<length)-1
            bitmap_rows.append(chosen)
        output.append(bitmap_rows)
    return output

if __name__ == '__main__':
    raw=(HERE/'stages.json').read_bytes()
    packet=json.loads(raw)
    output=build(packet)
    sizes=[a.bit_count() for st in output for a in st]
    all_mask_count=sum(len(st)*len(s['rule_primes']) for s,st in zip(packet['stages'],output))
    out={'stages_sha256':hashlib.sha256(raw).hexdigest(),'width':WIDTH,
         'unpruned_masks':all_mask_count,'retained_masks':sum(sizes),'max_masks_per_block':max(sizes),
         'selection_bitmaps':output}
    (HERE/'block-rules.json').write_text(json.dumps(out,indent=2)+'\n')
    print('masks before and after pruning:',all_mask_count,sum(sizes),'max per block:',max(sizes))
