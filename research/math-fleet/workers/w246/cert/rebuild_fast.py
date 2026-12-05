"""Rebuild the W246 alternate with immutable donor blobs and the original CaDiCaL release."""
import argparse
import base64
import gzip
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time
import urllib.request

WORKER='tharunekam/math-work'
UPSTREAM='lefttosolve2/open-math-agents'
EXPECTED='a03b746772c0edf22866a40d433bb268233308ffe53bca48025db1c5067e35a7'
TRACE='53fbef4cae82d8bab92722e56eb3c8b3519df9ef3a580acdc86bdcada560d0d6'
RECOVERED='0933decea44cb27b2edf4f5433e0961eae80cb8f1558609ac59e7742887f4966'
INPUTS={
  "geometry-h1/geometric_cnf.py": "ed54e0cdfdd22ec2ff3c07399e9be64927c339ef",
  "geometry-h1/fast-rup/fast-base.lean": "3cb0499d26671f434619b7d4fb72907022031d3f",
  "deps/build_h1.py": "a0428ea85dbcf86cc05b3a33fb64b4c9d3799e6e",
  "geometry-h1/fast-rup/geometry_words.py": "8f69800a86f7d5876a392b6926dfe87382eed6fa",
  "geometry-h1/fast-rup/clean_bridge.py": "6979b6e83480f99a7147c618450bda8aaaa4677e",
  "geometry-h1/fast-rup/base_offsets.py": "7efd8f910a6c135006d2f8f9acecb7e3802b444e",
  "geometry-h4/source/replay/trim.py": "3895194585fe9836c379c9e2636beea18617407a",
  "geometry-h4/source/geometric_cnf.py": "98caf2dc2476104294bb3bb80f0b67722c4c577c",
  "geometry-h4/source/cert/check_numeric_submission.py": "11bba26e1d2188148f99d9a6cbd92efae161b9fa",
  "geometry-h4/source/proofs/W93.lean": "a98d515f88361fc107d8488eb18a7c17e8300038",
  "deps/replay.py": "38b149206632a22524dd533b358ddc0a67d6b18f",
  "geometry-h1/render.py": "b4fd08b47e55e5178c32911e79a7b128805c8f8b",
  "w140-h4-r1-h1/opt/reproduce/inputs.py": "0377f8ba7daf5f2a98b94bf876c0da301f3a7a1b",
  "w140-h4-r1-h1/opt/reproduce/build.py": "55bd4f0aa4efb4a6c2dc70d8af327bd17ddbd632",
  "w140-h4-r1-h1/opt/reproduce/encoding.py": "505c141a3e7c50b193d2846539348414e5185056",
  "w140-h4-r1-h1/opt/reproduce/verify.py": "52fac01599b35141a525a8b690d94e80d5aa4cc9",
  "w140-h4-r1-h1/opt/reproduce/Replay.lean.in": "ec7a751c63bcf327574a51ace21beafac2c8b529"
}

def fetch_blob(repo,ident):
    url='https://api.github.com/repos/'+repo+'/git/blobs/'+ident
    headers={'User-Agent':'W246-proof-rebuild','Accept':'application/vnd.github+json'}
    if os.environ.get('GITHUB_TOKEN'): headers['Authorization']='Bearer '+os.environ['GITHUB_TOKEN']
    for attempt in range(4):
        try:
            with urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=90) as res:
                payload=json.load(res)
            break
        except (OSError,ValueError):
            if attempt==3: raise
            time.sleep(2**attempt)
    if payload['encoding']!='base64':raise ValueError('Blob encoding')
    raw=base64.b64decode(payload['content'])
    got=sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()
    if got!=ident: raise ValueError('Git blob digest mismatch: '+ident)
    return raw

def put(path,content):
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(content)

def main(a):
    root=a.scratch.resolve()
    out=a.output.resolve()
    cert=a.cert.resolve()
    root.mkdir(parents=True,exist_ok=True)
    out.mkdir(parents=True,exist_ok=True)
    for name,ident in INPUTS.items():put(root/name,fetch_blob(WORKER,ident))
    for filename in ('encoder.py','prove.py','render.py','compact.py','audit.py','fast_scan.py','seed13.lrat.gz'):
        put(root/'w246'/filename,(cert/filename).read_bytes())
    put(root/'w246/canonical-reduction.lean',fetch_blob(UPSTREAM,'cd54fd00d3bd3436a560df5b6d2f69d7e9cbec06'))
    put(root/'upstream-official-lint.py',fetch_blob(UPSTREAM,'1de1860775096b64aa201a05483e73a5b8309d61'))
    put(root/'w140-h4-r1-h1/opt/canonical-catalog.json.gz',gzip.compress(fetch_blob(UPSTREAM,'a9ce8999fa8f93813d0477e74a15f82f63133996'),mtime=0))
    (root/'geometry-h4/lrat-check').symlink_to(a.checker.resolve())
    def run(args, receipt_path=None):
        print('Running',args[0],flush=True)
        result=subprocess.run([sys.executable,'w246/'+args[0],*args[1:]],cwd=root,capture_output=True,text=True)
        if result.returncode:raise RuntimeError(result.stderr+'\n'+result.stdout)
        if receipt_path is not None:
            return json.loads((root / receipt_path).read_text())
        # Some pinned dependencies write progress before the program's final JSON.
        lines = result.stdout.splitlines(keepends=True)
        for i, line in enumerate(lines):
            if not line.startswith('{'):
                continue
            try:
                obj = json.loads(''.join(lines[i:]))
            except json.JSONDecodeError:
                continue
            if isinstance(obj, dict):
                return obj
        raise ValueError(f'{args[0]} did not produce a final JSON receipt: {result.stdout[-1500:]}')
    trace='seed2-core.lrat.gz'
    numerical=run(['prove.py','geometry-h1/geometric_cnf.py','deps/build_h1.py','deps/replay.py',
        str(a.solver.resolve()),str(a.checker.resolve()),trace,'--seed','2',
        '--options=--plain,--stabilizeonly,--no-chrono,--elim','--core','w246/seed13.lrat.gz'],
        receipt_path=Path(trace).with_suffix('.json'))
    if sha256(gzip.decompress((root/trace).read_bytes())).hexdigest()!=TRACE:raise ValueError(numerical)
    direct=run(['render.py',trace,'direct.lean'])
    pooled=run(['compact.py',trace,'direct.lean','pool.lean','--group','2'])
    fast=run(['fast_scan.py','pool.lean',trace,'final.lean'])
    final=(root/'final.lean').read_bytes()
    if len(final)!=518670 or sha256(final).hexdigest()!=EXPECTED:raise ValueError(fast)
    audit=run(['audit.py','final.lean',trace])
    if (audit['source_sha256']!=EXPECTED or audit['recovered_lrat_sha256']!=RECOVERED or
        audit['checker_exit']!=0 or not audit['official_lint']['ok'] or audit['official_lint']['errors'] or
        audit['total_scan_visits']!=1128883 or audit['source_derived_RUP_hints']!=177847):raise ValueError(audit)
    put(out/'proof.lean',final)
    put(out/trace,(root/trace).read_bytes())
    receipt=dict(input_git_blobs=INPUTS,solver_commit='3ff42f04384489916f017acd6d5e7cbfa7257be7',
        lrat_checker_commit='2e3b2dc0ecf938addbd779d42877b6ed69d9a985',
        canonical='f97ead2fcafe1e6643ad7760676cbe567e7fb1a4',numerical=numerical,
        explicit=direct,pooled=pooled,fast=fast,audit=audit)
    put(out/'reproduction.json',(json.dumps(receipt,indent=2)+'\n').encode())
    print('Reproduced',EXPECTED,'at',len(final),'bytes; independent C and upstream lint accepted.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for name in ('scratch','cert','solver','checker','output'):p.add_argument('--'+name,type=Path,required=True)
    main(p.parse_args())
