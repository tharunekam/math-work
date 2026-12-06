"""Checkpoint the two already-claimed native prefix searches on bounded hosted leases."""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time

from depth15_hosted import PROBLEM, RECEIPTS, head, read_at
from depth15_search import b3, cost
from depth16_global_optimize import push_file
from fractions import Fraction

CASES={
  'rank17':('depth17_signed_resume.js','depth17-four-prefix-03826.json','visited_new'),
  'rank19':('depth19_seven_driver.js','depth19-seven-03182643107161.json','nodes'),
}

def run(case,seconds):
    driver,name,counter=CASES[case]
    receipt=RECEIPTS/name
    stop=time.monotonic()+seconds
    with tempfile.TemporaryDirectory() as tmp:
        fragment=Path(tmp)/'work.json'
        while time.monotonic()<stop:
            snapshot=head()
            before=read_at(snapshot,receipt)
            if before is None: raise RuntimeError('missing required durable prefix seed')
            if before['complete']: return
            fragment.write_text(json.dumps(before))
            duration=max(1,min(420,int(stop-time.monotonic())))
            cmd=['node',str(PROBLEM/driver),str(fragment),str(duration)]
            subprocess.run(cmd,check=True)
            after=json.loads(fragment.read_text())
            assert after['prefix']==before['prefix']
            assert after[counter]>=before[counter] and after['cursor']>=before['cursor']
            if case=='rank17':
                witness=after['best']['row']; price=after['best']['price']
                previous=before['best']['price']
            else:
                witness=after['best']; price=after['price']; previous=before['price']
            assert witness==sorted(set(witness)) and b3(witness)
            assert cost(witness)==Fraction(*price)<=Fraction(*previous)
            if after['cursor']==before['cursor'] and after['complete']==before['complete']:
                raise RuntimeError('bounded lease advanced no completed search unit')
            newer=read_at(head(),receipt)
            if newer!=before:
                if newer[counter]>=after[counter] and newer['cursor']>=after['cursor']:
                    continue
                if newer['cursor']!=before['cursor']:
                    raise RuntimeError('a second writer advanced the same prescribed prefix')
            cursor='.'.join(map(str,after['cursor']))
            push_file(receipt,after,f'Erdos41: close {case} prefix subtrees through {cursor} at {price[0]}/{price[1]} (root 1 sorry)')
            print(case,after[counter],after['cursor'],price,flush=True)
            if after['complete']: return

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('case',choices=CASES)
    parser.add_argument('--seconds',type=int,default=7200)
    a=parser.parse_args();run(a.case,a.seconds)
