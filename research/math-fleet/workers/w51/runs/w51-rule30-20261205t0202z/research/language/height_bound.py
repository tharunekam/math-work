"""Compute the height of all reachable six-cell supports with ordinary Python."""

from collections import deque
from hashlib import sha256
import json


def transitions():
    steps = []
    for wall in (0,1):
        result = []
        for mask in range(64):
            bits = [(mask >> i) & 1 for i in range(6)]
            destinations = set()
            for outside in (0,1):
                cells = [wall,*bits,outside]
                nxt = sum((cells[i] ^ (cells[i+1] | cells[i+2])) << i for i in range(6))
                cross_check = (((mask << 1) | wall) ^ (mask | (mask >> 1) | (outside << 5))) & 63
                assert nxt == cross_check
                destinations.add(nxt)
            result.append(sum(1 << x for x in destinations))
        steps.append(result)
    return steps


def output():
    full = (1<<64)-1
    seen = {full}
    queue = deque([full])
    step = transitions()
    while queue:
        mask = queue.popleft()
        for wall in (0,1):
            new = 0
            active = mask
            while active:
                low = active & -active
                new |= step[wall][low.bit_length()-1]
                active ^= low
            if new not in seen:
                seen.add(new)
                queue.append(new)
    masks = sorted(seen,key=lambda x:(x.bit_count(),x))
    # Each earlier mask is smaller in cardinality, or a distinct mask of the
    # same cardinality. The latter can never be a subset of the current mask.
    height = []
    pred = []
    for i,m in enumerate(masks):
        h, j = 0, None
        outside = full ^ m
        for k in range(i):
            if height[k] >= h and masks[k] & outside == 0:
                h, j = height[k]+1, k
        height.append(h)
        pred.append(j)
    i = len(masks)-1
    chain = []
    while i is not None:
        chain.append(masks[i])
        i = pred[i]
    assert all(a!=b and a&b==b for a,b in zip(chain,chain[1:]))
    assert len(chain)==height[-1]+1
    digest = sha256(b''.join(m.to_bytes(8,'little') for m in sorted(masks))).hexdigest()
    return {'width':6, 'reachable_masks':len(masks), 'min_cardinality':min(x.bit_count() for x in masks),
            'reachable_masks_sha256':digest, 'maximum_strict_inclusions':height[-1],
            'one_longest_chain':[hex(m) for m in chain]}


if __name__=='__main__':
    print(json.dumps(output(),indent=2))
