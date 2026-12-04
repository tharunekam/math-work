"""Pack all 210 integer certificates in residue order for the independent verifier."""
import argparse
import gzip
import json
from pathlib import Path


def pack(directory):
    tables=[]
    for r in range(210):
        record=json.loads((directory/f'{r:03}.json').read_text())
        assert record['free_residues']=={str(p):r%p for p in (3,5,7)}
        assert record['shift_parity']==(1-r)%2
        assert record['cap']==31 and record['scale']==1024 and record['max_shift']==10_000_000
        tables.append([[int(z),w] for z,w in record['weight_by_shift'].items()])
    return gzip.compress(json.dumps(tables,separators=(',',':')).encode('ascii'),mtime=0)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('directory',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    args.output.write_bytes(pack(args.directory))
