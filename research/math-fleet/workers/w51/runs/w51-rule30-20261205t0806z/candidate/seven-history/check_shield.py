"""Independently reconstruct the sharp 44-tick eastern shield certificate."""
from array import array
from collections import Counter
import json
from pathlib import Path
import re
import sys

WIDTH = 18
SIZE = 1 << WIDTH
TARGET = 682
SEED = 0x1F9E755555555554

def successors(word):
    bits = [(word >> j) & 1 for j in range(WIDTH)]
    out = []
    for right in (0, 1):
        padded = [1, *bits, right]
        out.append(sum((padded[j] ^ (padded[j+1] | padded[j+2])) << j for j in range(WIDTH)))
    return out

def independent_table():
    left, right = array('I'), array('I')
    for word in range(SIZE):
        a, b = successors(word)
        left.append(a)
        right.append(b)
    ranks = bytearray(0 if (word & 1023) == TARGET else 255 for word in range(SIZE))
    changes = [ranks.count(0)]
    for age in range(1, 45):
        fresh = 0
        for word, old in enumerate(ranks):
            if old != 255:
                continue
            if ranks[left[word]] < age and ranks[right[word]] < age:
                ranks[word] = age
                fresh += 1
        changes.append(fresh)
    assert max(ranks) == 44 and sum(changes) == SIZE
    assert all(value == (0 if word & 1023 == TARGET else 1 + max(ranks[left[word]], ranks[right[word]]))
               for word, value in enumerate(ranks))
    return ranks, changes

def check_lean(path, ranks):
    source = Path(path).read_text()
    blocks = re.findall(r'private def block(\d+) : Tree :=\n([^\n]+)', source)
    assert len(blocks) == 64
    def rev6(i):
        return int(f'{i:06b}'[::-1], 2)
    for j, data in blocks:
        leaves = [int(x, 16) for x in re.findall(r'\(\.leaf (0x[0-9a-f]+)\)', data)]
        assert len(leaves) == 64
        for line, leaf in enumerate(leaves):
            page = 64 * rev6(line) + int(j)
            for bit in range(64):
                assert (leaf >> (6 * bit)) & 63 == ranks[64 * page + bit]
    root_nodes = re.search(r'private def root : Tree :=\n([^\n]+)', source).group(1)
    assert [int(i) for i in re.findall(r'block(\d+)', root_nodes)] == [rev6(i) for i in range(64)]

def physical_seed():
    cells = {i for i in range(SEED.bit_length()) if (SEED >> i) & 1}
    trace = []
    for t in range(45):
        east = sum((44+j+1 in cells) << j for j in range(10))
        trace.append((44 in cells, east))
        cells = {j for j in range(min(cells)-1, max(cells)+2)
                 if ((j-1 in cells) ^ ((j in cells) or (j+1 in cells)))}
    assert all(c for c, _ in trace[:44]) and trace[43][1] == 426 and trace[44][1] == TARGET
    assert all(east != TARGET for _, east in trace[:44])
    return {'initial_hex':hex(SEED),'center_index':44,'black_center_ages':[0,43],
            'east_at_43':426,'east_at_44':682,'first_settled':44}

if __name__ == '__main__':
    ranks, counts = independent_table()
    check_lean(sys.argv[1], ranks)
    print(json.dumps({'width':WIDTH,'rank_histogram':counts,'state_count':SIZE,
                      'directed_transitions_checked':2*SIZE,'maximum':max(ranks),
                      'full_line_witness':physical_seed()}, sort_keys=True))
