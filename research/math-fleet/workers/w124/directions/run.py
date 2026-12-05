import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from math import comb
from pathlib import Path
import subprocess
import time

base=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('--tables',type=Path,required=True)
parser.add_argument('--sizes',type=int,nargs='+',required=True)
parser.add_argument('--out',type=Path,required=True)
args=parser.parse_args()
args.out.mkdir(parents=True,exist_ok=True)
def check_design(i):
    for k in args.sizes:
        result=args.out/f'{i}-{k}.json'
        if result.exists() and json.loads(result.read_text())['labelled_sets']==comb(66,k):continue
        candidates=args.out/f'{i}-{k}-candidates.jsonl'
        task=subprocess.run([str(base/'pencils'),str(i),str(k),'0','65',str(args.tables),str(candidates)],capture_output=True,text=True,check=True)
        row=json.loads(task.stdout);assert row['labelled_sets']==comb(66,k)
        assert len(candidates.read_text().splitlines())==row['nontrivial_completions']
        temp=result.with_suffix('.tmp');temp.write_text(json.dumps(row,indent=2)+'\n');temp.replace(result)
        print(row,flush=True)
with ThreadPoolExecutor(max_workers=3) as pool: list(pool.map(check_design,[1,2,3]))
