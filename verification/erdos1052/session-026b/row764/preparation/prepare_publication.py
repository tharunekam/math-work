#!/usr/bin/env python3
"""Prepare exact owned-file trees only; root/API code performs nonforced CAS."""
import argparse, hashlib, importlib.util, json, subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
REPO=ROOT.parents[1]/'e1052-worktree'
PACKET='verification/erdos1052/session-026b/row764/'
SESSION='sess-20261214-0607-026b'
SCOPE='h3_ordinary14653_row764_segmented_026b'
CLAIM='733a8feb231069906739533002955426888c8450'

def git(*args):return subprocess.check_output(['git',*args],cwd=REPO)
def binding(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--mode',choices=['freeze','activate'],required=True)
    parser.add_argument('--source-freeze');args=parser.parse_args()
    assert not git('status','--porcelain').strip(),'Dirty shared checkout'
    head=git('rev-parse','HEAD').decode().strip();tree=git('rev-parse','HEAD^{tree}').decode().strip()
    subprocess.run(['git','merge-base','--is-ancestor',CLAIM,'HEAD'],cwd=REPO,check=True)
    spec=importlib.util.spec_from_file_location('row764_exact_publisher',ROOT/'harness/publish_owned.py')
    publisher=importlib.util.module_from_spec(spec);spec.loader.exec_module(publisher)
    publisher.assert_current_claim(REPO)
    inventory=json.loads((ROOT/'preparation/inventory.json').read_text())
    files={}
    for row in inventory['files']:
        raw=(ROOT/row['path']).read_bytes()
        assert binding(raw)=={k:row[k] for k in ('bytes','sha256','git_blob')},row['path']
    if args.mode=='freeze':
        for row in inventory['files']:files[PACKET+row['path']]=(ROOT/row['path']).read_text()
        for path in ['preparation/inventory.json','preparation/adaptation-log.json','preparation/focused-checks.json',
                     'preparation/prepare_packet.py','preparation/check_packet.py','preparation/prepare_publication.py','selection/claim-readback.json',
                     'preparation/ownership-formatting-rejection.json','preparation/ownership-formatting-readback.json']:
            files[PACKET+path]=(ROOT/path).read_text()
        reviews=sorted((ROOT.parent/'review-764').glob('*review*.json'))
        assert any(p.name=='core-packet-peer-review.json' for p in reviews),'Independent final core review required before publication'
        core=json.loads((ROOT.parent/'review-764/core-packet-peer-review.json').read_text())
        assert hashlib.sha256((ROOT.parent/'review-764/core-packet-peer-review.json').read_bytes()).hexdigest()=='d8253ecd14ce9911ca98bc08ccb3bebfe900d7a042ec77713b2136da5f7cc21a'
        files[PACKET+'review/review_core.py']=(ROOT.parent/'review-764/review_core.py').read_text()
        for p in reviews:files[PACKET+'review/'+p.name]=p.read_text()
        for name in ['core-review.stdout','core-review.stderr','original-tree.stdout','original-tree.stderr']:
            files[PACKET+'review/'+name]=(ROOT.parent/'review-764'/name).read_text()
        status='Freeze the reviewed exact row764 dynamic full-cursor packet and independent original literal contracts. All18 core files, immutable dependency/runtime/verifier bytes, input binding, focused preparation checks and independent reviews are durable. No workflow is installed by this source freeze; no generation, Lean proof or actualN is asserted. The forthcoming separate activation must consume these unchanged controls.'
    else:
        assert args.source_freeze and len(args.source_freeze)==40,'Immutable reviewed source freeze required'
        for row in inventory['files']:
            assert git('show',args.source_freeze+':'+PACKET+row['path'])==(ROOT/row['path']).read_bytes(),row['path']
        workflow='.github/workflows/e1052-row764-026b.yml'
        assert subprocess.run(['git','cat-file','-e','HEAD:'+workflow],cwd=REPO,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode!=0,'Workflow already installed; inspect actual runs first'
        files[workflow]=(ROOT/'harness/prepared-workflow.yml').read_text()
        status=f'Activate only the exact reviewed row764 workflow, byte-identical to the prepared template at{args.source_freeze}. It generates complete original cursors, publishes immutable source bytes, and requires all strict compiler/kernel/literal/axiom gates with unchanged3500MiB/300second limits. ActualN and proof outcome remain pending until the genuine run and full-artifact authentication; preserve every peer scope.'
    for path,text in files.items():
        existing=subprocess.run(['git','show','HEAD:'+path],cwd=REPO,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        assert existing.returncode!=0 or existing.stdout==text.encode(),'Refusing conflicting existing owned file: '+path
    utc=datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')
    note=f'\n\n### Row764 {args.mode} checkpoint — {SESSION}\n\nCLAIMED({SESSION}, {utc}) — {SCOPE}. {status}\n'
    files['SWARM_STATE.md']=git('show','HEAD:SWARM_STATE.md').decode()+note
    output=ROOT/'publication';output.mkdir(exist_ok=True)
    payload={'mode':args.mode,'base_head':head,'base_tree':tree,'claim_commit':CLAIM,'scope':SCOPE,'files':files,
             'identities':[{'path':p,**binding(s.encode())}for p,s in files.items()]}
    dest=output/(args.mode+'-upload.json');dest.write_text(json.dumps(payload))
    print(json.dumps({'mode':args.mode,'head':head,'tree':tree,'files':len(files),'payload_bytes':dest.stat().st_size,'payload':str(dest)}))

if __name__=='__main__':main()
