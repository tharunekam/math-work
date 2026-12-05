"""Build the existing OMA publisher's archive entry from the genuine clean-check artifact."""
import argparse
import hashlib
import json
from pathlib import Path
from zipfile import ZipFile
from urllib.parse import urlparse

ROOT = Path(__file__).resolve().parents[3]

def prepare(family, artifact, run_url, source_commit, output):
    folder = ROOT / ('turn2/a093811-' + family) / 'stage'
    checked = json.loads((folder / 'checked-clean-fork.json').read_text())
    path = checked['path']
    leaf = Path(path).stem
    side = 'H3' if family == 'tail' else 'H2'
    worker = 'w155' if family == 'tail' else 'w156'
    if not urlparse(run_url).path.startswith('/tharunekam/math-work/actions/runs/'):
        raise ValueError('expected the immutable verification run')
    proof = (folder / path).read_bytes()
    with ZipFile(artifact) as bundle:
        receipt = bundle.read('verdict.json')
        verdict = json.loads(receipt)
        if (verdict.get('file'), verdict.get('target'), verdict.get('verdict')) != (
                path, 'OMA.R_oeis_a093811_R1_H3_R1.' + side, 'accepted'):
            raise ValueError('the official receipt did not accept this exact step')
        if bundle.read('check.exit').strip() != b'0':
            raise ValueError('the stock checker did not exit successfully')
        if bundle.read('diff.tsv').decode().strip() != 'A\t' + path:
            raise ValueError('unexpected clean fork diff')
        if bundle.read('proof.sha256').decode().strip().split() != [checked['sha256'], path]:
            raise ValueError('the checked proof hash or path disagrees with the source')
        if 'canonical '+checked['commit'] not in bundle.read('setup.log').decode():
            raise ValueError('the clean checker used a different fork commit')
    if hashlib.sha256(proof).hexdigest() != checked['sha256']:
        raise ValueError('the file changed since clean fork verification')
    archive = 'verification/oma-publication/'
    entry = dict(path=path, kind='new exact proof', blob=checked['blob'], sha256=checked['sha256'],
                 source=archive+path, source_branch='research/math-fleet/'+worker,
                 source_commit=source_commit, source_path='research/math-fleet/workers/'+worker+'/'+path,
                 receipt=archive+'receipts/'+leaf+'.json', receipt_sha256=hashlib.sha256(receipt).hexdigest(),
                 checked_against=checked['base'], checker_run=run_url, author_worker=worker,
                 clean_fork='tharunekam/open-math-agents', clean_branch=checked['ref'].removeprefix('refs/heads/'),
                 clean_commit=checked['commit'], clean_checked_against=checked['base'],
                 formal_commit='9097e2f90e66d2f6244209cb1c07f7120d17ec53')
    for filename, raw in [(entry['source'], proof), (entry['receipt'], receipt),
                          ('manifest-entry.json', (json.dumps(entry,indent=2)+'\n').encode())]:
        dest = output / filename
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(raw)
    return entry

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('family', choices=['tail','earlier'])
    parser.add_argument('artifact', type=Path)
    parser.add_argument('run_url')
    parser.add_argument('source_commit')
    parser.add_argument('output', type=Path)
    args=parser.parse_args()
    print(json.dumps(prepare(args.family,args.artifact,args.run_url,args.source_commit,args.output),indent=2))
