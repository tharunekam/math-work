"""Rebuild the exact checked geometric modules and archive them against their known digests."""
from pathlib import Path
import argparse
import json
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT/'assembly'), str(ROOT/'rup')]
from research_job import extract
from semantic_modular import generate

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        tree,sources=tmp/'tree',tmp/'sources'
        tree.mkdir(); sources.mkdir()
        extract(tree)
        nodes=json.loads((tree/'TREE.json').read_bytes())['nodes']
        leaves=sorted(k for k,v in nodes.items() if v['status']=='solved')
        if len(leaves)!=150:
            raise ValueError('Expected all 150 paths')
        subprocess.run([sys.executable, str(ROOT/'rup/semantic_base.py'), str(sources/'W40SemanticBase.lean')],check=True)
        for node in leaves:
            generate(tree,node,sources/('W40Leaf'+node+'.lean'))
        h=ROOT/'hosted'
        subprocess.run([sys.executable, str(h/'package_verified.py'), str(sources), str(h/'exact-statement/Complete.lean'), str(h/'exact-statement/Cover.lean'), str(h/'verified-geometric-sources.json'), str(args.archive.resolve())],check=True)

if __name__=='__main__':
    main()
