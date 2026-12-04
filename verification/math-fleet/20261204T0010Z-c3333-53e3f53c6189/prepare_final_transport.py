#!/usr/bin/env python3
"""Seal the final handoff and build local connector payloads without networking."""
from pathlib import Path
from datetime import datetime, timezone
import base64
import hashlib
import json
import re
import shutil

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'final-handoff'
TRANSPORT = ROOT / 'final-transport'
PREFIX = 'verification/math-fleet/20261204T0010Z-c3333-53e3f53c6189'


def metadata(p):
    data = p.read_bytes()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob': hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()}


def main():
    if TRANSPORT.exists():
        if (TRANSPORT/'index.json').exists():
            raise SystemExit('Refusing to replace a sealed transport')
        # Only this script's reproducible, unsealed failed transport is removed.
        shutil.rmtree(TRANSPORT)
    packet = ROOT / 'hosted-lean-review-v4'
    manifest = json.loads((packet/'MANIFEST.json').read_text())
    rows = manifest.get('files') or manifest.get('payload_files')
    if not rows:
        raise ValueError('Unrecognized hosted packet manifest')
    for row in rows:
        p = packet/row['path']
        actual = metadata(p)
        if actual['sha256'] != row['sha256'] or actual['bytes'] != row['bytes']:
            raise ValueError('Hosted manifest mismatch: '+row['path'])
    previous = SOURCE/'hosted-lean'
    historical = SOURCE/'historical/hosted-lean-v1'
    if historical.exists():
        if metadata(previous/'MANIFEST.json') != metadata(packet/'MANIFEST.json'):
            raise ValueError('Existing hosted request differs from frozen v4')
    else:
        shutil.move(previous, historical)
        shutil.copytree(packet, previous, ignore=shutil.ignore_patterns('__pycache__'))
    shutil.copyfile(ROOT/'prepare_main_certificate.py', SOURCE/'certificates/main-c3333/prepare_main_certificate.py')
    shutil.copyfile(Path(__file__), SOURCE/'prepare_final_transport.py')
    status = json.loads((SOURCE/'STATUS.json').read_text())
    status['recorded_at'] = datetime.now(timezone.utc).isoformat()
    status['hosted_lean'].update({'packet_revision':4, 'helper_request_revision':3,
                                 'packet_manifest_sha256':metadata(packet/'MANIFEST.json')['sha256'],
                                 'source_and_static_reviews_passed':True,
                                 'actual_receipt_console_recovery_prepared':True})
    (SOURCE/'STATUS.json').write_text(json.dumps(status,indent=2)+'\n')
    inventory = {'created_utc': datetime.now(timezone.utc).isoformat(), 'root_prefix': PREFIX,
                 'files': [{'path':str(p.relative_to(SOURCE)),**metadata(p)}
                           for p in sorted(SOURCE.rglob('*')) if p.is_file() and p.name!='HANDOFF-MANIFEST.json'],
                 'self_excluded':'HANDOFF-MANIFEST.json',
                 'remote_persistence_not_asserted_by_local_assembly':True}
    (SOURCE/'HANDOFF-MANIFEST.json').write_text(json.dumps(inventory,indent=2)+'\n')
    TRANSPORT.mkdir()
    old = json.loads((ROOT/'handoff-transport/index.json').read_text())
    reusable = {b['git_blob'] for b in old['blobs']}
    entries, blobs, chunks = [], [], []
    for p in sorted(SOURCE.rglob('*')):
        if not p.is_file():
            continue
        relative = str(p.relative_to(SOURCE))
        data = p.read_bytes()
        binary = p.name.endswith('.gz') or p.name.startswith('proof-gzip.part-')
        if binary:
            meta = metadata(p)
            row = {'path':PREFIX+'/'+relative,**meta,'base64_bytes':4*((len(data)+2)//3),
                   'reuse_existing_store':meta['git_blob'] in reusable, 'chunks':[]}
            if not row['reuse_existing_store']:
                encoded = base64.b64encode(data).decode('ascii')
                for i,offset in enumerate(range(0,len(encoded),500000)):
                    name = f"{meta['git_blob']}-{i:03d}.txt"
                    part = encoded[offset:offset+500000]
                    (TRANSPORT/name).write_text(part)
                    row['chunks'].append(name)
                    chunks.append({'path':name,'bytes':len(part)})
            blobs.append(row)
        else:
            content = data.decode('utf-8')
            if re.search(r'Automation_[0-9a-f]{32}', content):
                raise ValueError('Private automation identifier in public text: '+relative)
            entries.append({'path':PREFIX+'/'+relative,'mode':'100644','type':'blob','content':content})
    entries.append({'path':'.github/workflows/c3333-independent-lean.yml',
                    'mode':'100644','type':'blob','content':(packet/'replay.yml').read_text()})
    text_payload = json.dumps(entries)
    (TRANSPORT/'tree-text.json').write_text(text_payload)
    text_chunks = []
    for i, offset in enumerate(range(0, len(text_payload), 500000)):
        name = f'tree-text-{i:03d}.jsonpart'
        part = text_payload[offset:offset+500000]
        (TRANSPORT/name).write_text(part)
        text_chunks.append({'path': name, 'bytes': len(part)})
    index = {'blobs':blobs,'chunks':chunks,'text_entries':len(entries),
             'text_chunks':text_chunks,
             'text_payload_bytes':(TRANSPORT/'tree-text.json').stat().st_size,
             'local_manifest_sha256':metadata(SOURCE/'HANDOFF-MANIFEST.json')['sha256'],
             'parent_expected':'0c833a904e51302f102718fe1b4fc91989b8b949'}
    (TRANSPORT/'index.json').write_text(json.dumps(index,indent=2)+'\n')
    print(json.dumps({'files':len(inventory['files'])+1,'binary_blobs':len(blobs),
                      'binary_bytes':sum(b['bytes'] for b in blobs),
                      'new_transport_chunks':len(chunks),'text_entries':len(entries),
                      'text_payload_bytes':index['text_payload_bytes'],
                      'manifest_sha256':index['local_manifest_sha256']},indent=2))


if __name__ == '__main__':
    main()
