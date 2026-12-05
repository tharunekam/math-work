"""Compare absolute-index seeding with a local seed relocated once per trie column."""
from pathlib import Path
import argparse
import json
import subprocess
import build


def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('work',type=Path);p.add_argument('trees',type=Path)
    p.add_argument('--lean',default='lean');p.add_argument('--offset',type=int,default=1792);p.add_argument('--count',type=int,default=32);a=p.parse_args()
    d=a.work.resolve();common=build.digest(d/'Common.olean');version=subprocess.check_output([a.lean,'--version'],text=True).strip()
    def check(n,s):
        row=build.measure(n,s,d,a.lean,version,common);print(n, row['elapsed_seconds'],flush=True);return row
    records=[check('LocalShift',(build.HERE/'LocalShift.lean').read_text())]
    counts=[sum(x=='0'for x in line.split()[4:])for line in a.trees.read_text().splitlines()]
    i=a.offset;n=a.count;base=sum(counts[:i]);span=sum(counts[i:i+n]);full=17329
    names=[]
    for mode in ['Absolute','Local','Lifted']:
        nm=f'{mode}{i}x{n}';names.append(nm)
        imp='LocalShift'if mode!='Lifted'else names[1]
        src=f'import {imp}\n'+build.HEADER.format(name=nm)
        if mode!='Lifted':
            begin=base if mode=='Absolute'else 0
            src+=f'def chunk : Piece {i} {n} {begin} {span} := independently {i} {n} {begin} {span} {full} (by decide +kernel) {build.CACHE}\n'
        else:
            src+=f'def chunk : Piece {i} {n} {base} {span} := shiftPiece {base} {full} {names[1]}.chunk {build.CACHE}\n'
        src+=f'end {nm}\n#print axioms {nm}.chunk\n'
        records.append(check(nm,src))
    nm=f'Compare{i}x{n}'
    src=f'''import {names[0]}
import {names[2]}
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000
theorem {nm}.exact : {names[0]}.chunk.board = {names[2]}.chunk.board := rfl
#print axioms {nm}.exact
'''
    records.append(check(nm,src))
    (d/(nm+'-summary.json')).write_text(json.dumps({'region_offset':i,'count':n,'world_offset':base,'world_span':span,'runs':records},indent=2)+'\n')
if __name__=='__main__':main()
