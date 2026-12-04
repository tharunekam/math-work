"""Replay the local calculations needed to extend the 26/27-site field result."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
BASE=Path(__file__).resolve().parent
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    with TemporaryDirectory() as tmp:
        for name,suffix in [('ten_low_witness','json'),('nine_rigid_pairs','jsonl'),('two_eisenstein_blocks','jsonl')]:
            recorded=BASE/(name+'.'+suffix);out=Path(tmp)/recorded.name
            with out.open('wb') as f:subprocess.run([sys.executable,str(BASE/(name+'.py'))],cwd=BASE,stdout=f,check=True)
            if digest(out)!=digest(recorded):raise SystemExit(recorded.name+' mismatch')
            print(recorded.name,digest(out))
            if name=='ten_low_witness':
                j=json.loads(out.read_text())
                assert len(j['profiles'])==5 and all(not t['counts'] and not t['W_le_36'] for t in j['hex_cases'])
            if name=='nine_rigid_pairs':
                js=[j for j in map(json.loads,out.read_text().splitlines()) if j['seeds'][1]=='obtuse']
                assert len(js)==2 and all(not t['pairs'] and not t['generic_open'] and not t['special_open'] for t in js)
            if name=='two_eisenstein_blocks':
                js=[j for j in map(json.loads,out.read_text().splitlines()) if j['seeds']==['center_triangle','center_triangle']]
                assert len(js)==1 and all(not js[0][k] for k in ['valid_distinct_placements','open_generic_rank_one','open_generic_rank_two','open_exceptions'])
        print('PASS. K=Q(sqrt(-3)), W>=37 for general-position ten-site six-distance sets. With 26/27 base, n=28,29 field bound.')
if __name__=='__main__':main()
