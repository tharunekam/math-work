#!/usr/bin/env python3
"""Prepare owned row763 trees; the caller separately performs nonforced CAS."""
import argparse, hashlib, importlib.util, json, subprocess
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
REPO = ROOT.parents[1] / 'e1052-worktree'
PACKET = 'verification/erdos1052/session-026b/row763/'
SESSION = 'sess-20261214-0607-026b'
SCOPE = 'h3_ordinary7229_row763_segmented_026b'
CLAIM = '305439ed2ffc167d2a14e700c1ca23152123c00b'

def git(*args):
    return subprocess.check_output(['git', *args], cwd=REPO)

def binding(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--mode', choices=['freeze', 'activate'], required=True)
    parser.add_argument('--source-freeze')
    parser.add_argument('--peer-review-sha256')
    args = parser.parse_args()
    assert not git('status', '--porcelain').strip(), 'Dirty shared checkout'
    head = git('rev-parse', 'HEAD').decode().strip()
    tree = git('rev-parse', 'HEAD^{tree}').decode().strip()
    subprocess.run(['git', 'merge-base', '--is-ancestor', CLAIM, 'HEAD'], cwd=REPO, check=True)
    specification = importlib.util.spec_from_file_location('row763_exact_publisher', ROOT / 'harness/publish_owned.py')
    publisher = importlib.util.module_from_spec(specification)
    specification.loader.exec_module(publisher)
    publisher.assert_current_claim(REPO)
    actual_claim = json.loads(git('show', 'HEAD:' + PACKET + 'claim.json'))
    assert actual_claim['scope'] == SCOPE and actual_claim['session_id'] == SESSION and actual_claim['status'] == 'CLAIMED'
    inventory = json.loads((ROOT / 'preparation/inventory.json').read_text())
    for row in inventory['files']:
        assert binding((ROOT / row['path']).read_bytes()) == {key: row[key] for key in ('bytes', 'sha256', 'git_blob')}, row['path']
    files = {}
    if args.mode == 'freeze':
        assert args.peer_review_sha256 and len(args.peer_review_sha256) == 64, 'Exact independently approved review digest required'
        review_root = ROOT.parent / 'review-763'
        core_review = review_root / 'core-packet-peer-review.json'
        assert hashlib.sha256(core_review.read_bytes()).hexdigest() == args.peer_review_sha256
        for row in inventory['files']:
            files[PACKET + row['path']] = (ROOT / row['path']).read_text()
        for relative in ['preparation/inventory.json', 'preparation/adaptation-log.json', 'preparation/focused-checks.json',
                         'preparation/prepare_packet.py', 'preparation/check_packet.py', 'preparation/prepare_publication.py',
                         'selection/claim-readback.json', 'selection/prepare_claim.py', 'publication/verify_publication.py']:
            files[PACKET + relative] = (ROOT / relative).read_text()
        for path in sorted(review_root.iterdir()):
            if path.is_file() and path.suffix in ('.json', '.py', '.stdout', '.stderr'):
                files[PACKET + 'review/' + path.name] = path.read_text()
        status = ('Freeze the independently reviewed exact row763 dynamic full-cursor packet and literal original contracts. '
                  'All18 core files, immutable dependency/runtime/verifier bytes, input binding, focused preparation checks and independent reviews are durable. '
                  'This source freeze installs no workflow and asserts no generation, Lean proof or actualN. The separate activation must consume unchanged controls.')
    else:
        assert args.source_freeze and len(args.source_freeze) == 40, 'Immutable reviewed source freeze required'
        for row in inventory['files']:
            assert git('show', args.source_freeze + ':' + PACKET + row['path']) == (ROOT / row['path']).read_bytes(), row['path']
        workflow = '.github/workflows/e1052-row763-026b.yml'
        assert subprocess.run(['git', 'cat-file', '-e', 'HEAD:' + workflow], cwd=REPO, stdout=subprocess.DEVNULL,
                              stderr=subprocess.DEVNULL).returncode != 0, 'Workflow already installed; inspect actual runs first'
        files[workflow] = (ROOT / 'harness/prepared-workflow.yml').read_text()
        status = (f'Activate only the exact reviewed row763 workflow, byte-identical to its prepared template at{args.source_freeze}. '
                  'It generates complete original cursors, publishes immutable source bytes, and requires all strict compiler/kernel/literal/axiom gates '
                  'with unchanged3500MiB/300second limits. ActualN and proof outcome remain pending until the genuine run and complete artifact authentication. '
                  'Preserve every peer scope and the registered H3 assembly.')
    for path, text in files.items():
        existing = subprocess.run(['git', 'show', 'HEAD:' + path], cwd=REPO, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        assert existing.returncode != 0 or existing.stdout == text.encode(), 'Refusing conflicting existing owned file: ' + path
    utc = datetime.now(timezone.utc).strftime('%Y-%m-%d %H:%M:%S UTC')
    note = f'\n\n### Row763 {args.mode} checkpoint — {SESSION}\n\nCLAIMED({SESSION}, {utc}) — {SCOPE}. {status}\n'
    files['SWARM_STATE.md'] = git('show', 'HEAD:SWARM_STATE.md').decode() + note
    output = ROOT / 'publication'
    output.mkdir(exist_ok=True)
    payload = {'mode': args.mode, 'base_head': head, 'base_tree': tree, 'claim_commit': CLAIM, 'scope': SCOPE,
               'files': files, 'identities': [{'path': path, **binding(text.encode())} for path, text in files.items()]}
    destination = output / (args.mode + '-upload.json')
    destination.write_text(json.dumps(payload))
    print(json.dumps({'mode': args.mode, 'head': head, 'tree': tree, 'files': len(files),
                      'payload_bytes': destination.stat().st_size, 'payload': str(destination)}))

if __name__ == '__main__':
    main()
