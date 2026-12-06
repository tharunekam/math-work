"""Extract the exact branch/leaf tree and starting colors from a Lean certificate."""
import argparse
import hashlib
import json
import re
from pathlib import Path

ALPHABET = ''.join(chr(i) for i in range(33, 127) if i not in (34, 92))
TOKEN = re.compile(r'\s*(?:\(br (\d+)|\((kS|k) (\d+) (\d+) (0x[0-9a-f]+|"[^"\\]*")\)|(\)))')

def decode(source):
    source_parts = source.split('end OMA.W315FirstRed')
    assert len(source_parts) == 2
    prefix, _, expr = source_parts[0].partition('theorem closed')
    assert expr
    expr = expr.partition(':=')[2].strip()
    rounds = list(map(int, re.search(r'reject3 218 g (\d+) (\d+) (\d+) (\d+) h', prefix).groups()))
    masks = [int(re.search(fr'def root{color}\d+ : Nat := (0x[0-9a-f]+)',prefix)[1],16) for color in 'RB']
    assert not masks[0] & masks[1]
    assert all(mask.bit_length() <= 218 for mask in masks)
    nodes=bytearray(); stack=['tree']; offset=0;blocks=0;leaves=0
    def extract(n,height):
        if not n & 1:
            nodes.append(255)
            return n >> 1,1
        assert height > 0
        p=(n>>1)&255
        assert p < 218
        nodes.append(p)
        after, left = extract(n >> 9,height-1)
        after, right = extract(after,height-1)
        return after,left+right
    while stack:
        token=TOKEN.match(expr,offset)
        assert token is not None, offset
        offset=token.end(); expected=stack.pop()
        if token[6]:
            assert expected == ')'
        elif token[1]:
            assert expected == 'tree'
            p=int(token[1]);assert p<218
            nodes.append(p);stack.extend([')','tree','tree'])
        else:
            assert expected == 'tree'
            g,h=int(token[3]),int(token[4]);literal=token[5]
            if token[2]=='k':
                assert literal.startswith('0x')
                value=int(literal,16)
            else:
                assert literal[0]==literal[-1]=='"'
                value=0
                for c in reversed(literal[1:-1]):
                    value = value*92 + ALPHABET.index(c)
            rem,count=extract(value,h)
            assert rem==0 and 0<count<=2**g
            blocks+=1;leaves+=count
    assert not expr[offset:].strip()
    assert len(nodes)==2*leaves-1
    units=[(p,c) for mask,c in zip(masks,[1,-1]) for p in range(218) if mask&(1<<p)]
    return nodes,units,{'blocks':blocks,'lanes':leaves,'rounds':rounds,'tree_sha256':hashlib.sha256(nodes).hexdigest(),'units':units}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('source',type=Path);p.add_argument('tree',type=Path);p.add_argument('units',type=Path);a=p.parse_args()
    nodes,units,stats=decode(a.source.read_text())
    a.tree.write_bytes(nodes);a.units.write_text(''.join(f'{n} {c}\n' for n,c in units))
    print(json.dumps(stats,sort_keys=True))
