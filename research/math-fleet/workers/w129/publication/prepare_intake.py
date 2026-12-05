"""Prepare an additive official publisher intake edit from a verified clean receipt."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from verify_clean_parent import BASE, FILE, HEAD, SOURCE, TREE

DIR='verification/oma-publication'
NAME=Path(FILE).stem

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for a in ('math_work_repo','main_commit','worker_commit','worker_path','source','receipt_dir','dest'):
        p.add_argument(a)
    a=p.parse_args();repo=Path(a.math_work_repo);receipt_dir=Path(a.receipt_dir);dest=Path(a.dest)
    def show(*args):return subprocess.check_output(['git','--no-lazy-fetch','-C',repo,*args])
    raw=Path(a.source).read_bytes();verdict=(receipt_dir/'clean-verdict.json').read_bytes()
    clean=json.loads((receipt_dir/'clean-check.json').read_text());v=json.loads(verdict)
    if (clean.get('git_commit')!=HEAD or clean.get('git_tree')!=TREE or clean.get('base_commit')!=BASE or
        clean.get('exit_code')!=0 or clean.get('source_sha256')!=SOURCE or
        clean.get('verdict_sha256')!=sha256(verdict).hexdigest() or
        sha256(raw).hexdigest()!=SOURCE or v.get('verdict')!='accepted' or v.get('file')!=FILE):
        raise ValueError('incomplete clean verification')
    if show('show',a.worker_commit+':'+a.worker_path)!=raw:raise ValueError('worker source readback differs')
    old=show('show',a.main_commit+':'+DIR+'/ready.json')
    manifest=json.loads(old)
    # Preserve every existing entry, pair and top-level property byte-for-byte.
    dump=lambda data:(json.dumps(data,indent=2,ensure_ascii=False)+'\n').encode()
    if dump(manifest)!=old:raise ValueError('publisher intake format changed')
    arc_source=DIR+'/'+FILE;arc_receipt=DIR+'/receipts/'+NAME+'.json'
    row={'blob':'49e5000ce9d571a00068c6073c4ee970487dea8c','checked_against':BASE,
         'kind':'new reduction','path':FILE,'receipt':arc_receipt,
         'receipt_sha256':sha256(verdict).hexdigest(),'sha256':SOURCE,'source':arc_source,
         'source_branch':'research/math-fleet/w129','source_commit':a.worker_commit,
         'source_path':a.worker_path}
    matches=[r for r in manifest['files'] if r['path']==FILE]
    if matches:
        if (len(matches)!=1 or matches[0]['sha256']!=SOURCE or
            show('show',a.main_commit+':'+matches[0]['source'])!=raw):
            raise ValueError('occupied intake path with different source')
        print('already enrolled with the exact source');return
    for key,data in [(arc_source,raw),(arc_receipt,verdict)]:
        if show('ls-tree',a.main_commit,'--',key) and show('show',a.main_commit+':'+key)!=data:
            raise ValueError('occupied archive location '+key)
    manifest['files'].append(row)
    dest.mkdir(parents=True,exist_ok=True)
    (dest/'ready.json').write_bytes(dump(manifest));(dest/'reduction.lean').write_bytes(raw)
    (dest/'verdict.json').write_bytes(verdict);(dest/'entry.json').write_text(json.dumps(row,indent=2)+'\n')
    print('Added one checked reduction to the proposed intake. Existing rows:',len(manifest['files'])-1)

if __name__=='__main__':main()
