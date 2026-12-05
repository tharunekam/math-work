"""Compute and independently replay the assigned order-18 parents for target 574."""
import argparse
import gzip
import hashlib
import json
import subprocess
import sys
from pathlib import Path

def run(row, source, roster, out, timeout):
    cert = out / f'case-{row:04d}.json.gz'
    if not cert.exists():
        command = [sys.executable, str(source/'one_link_local_tree.py'),str(roster),str(out),
                   '--target','89','--cap18','485','--nodes','20000','--rows',str(row)]
        subprocess.run(command, check=True, timeout=timeout)
    result = subprocess.check_output([sys.executable,str(source/'verify_one_link_tree.py'),
                                    str(roster),'--target','89','--cap18','485',str(cert)],text=True)
    receipt = json.loads(result)
    assert receipt['row']==row
    receipt['witness_sha256']=hashlib.sha256(cert.read_bytes()).hexdigest()
    return receipt

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('source',type=Path);ap.add_argument('out',type=Path)
    ap.add_argument('--shard',type=int,required=True);ap.add_argument('--shards',type=int,default=24)
    ap.add_argument('--seconds',type=int,default=420);a=ap.parse_args()
    assert 0<=a.shard<a.shards and a.seconds>0
    roster=a.source/'order18-485-masks.gz';raw=gzip.decompress(roster.read_bytes())
    assert len(raw)==823*102 and hashlib.sha256(raw).hexdigest()=='c8d03e2005eed1fcc5617f7c6305da317696f1e072eac743dc8cdcba59426257'
    a.out.mkdir(parents=True,exist_ok=True)
    rows=list(range(128+a.shard,823,a.shards));records=[];unresolved=[]
    for row in rows:
        try:records.append(run(row,a.source,roster,a.out,a.seconds))
        except (subprocess.SubprocessError,AssertionError,ValueError,OSError) as e:
            unresolved.append({'row':row,'diagnostic':repr(e)})
        (a.out/'receipt.json').write_text(json.dumps({'rows':rows,'verified':records,'unresolved':unresolved},separators=(',',':')))
    if unresolved:raise SystemExit(2)
