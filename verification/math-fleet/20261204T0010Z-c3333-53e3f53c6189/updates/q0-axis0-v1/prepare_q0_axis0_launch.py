#!/usr/bin/env python3
"""Assemble the exact signed quadrant-counter check from independently sealed inputs."""
import argparse
import json
import re
from datetime import datetime, timezone
from pathlib import PurePosixPath
from prepare_bridge_update import ROOT, PREFIX, frozen, meta, encoded

PACKET = 'hosted-lean-q0-axis0-v1'
SOURCE = 'c3333-q0-axis0-soundness-v1'
SOURCE_MANIFEST = '600cc0f85d49055a6ddb8c233157334723397b5e640d662fcc716c47c64fb23e'
SOURCE_SHA = '25ce456037d1ee206e68e861e4f8bafdb662c47d30ac3ce5e9c0725f143fe3e4'
WORKFLOW = '.github/workflows/c3333-q0-axis0.yml'
SIGNED = 'hosted-lean-signed-gates-v2'
SIGNED_RUN = 47267141299
SIGNED_RAW = 'dcaa3b3f00c8f857024f5ffb629d0f655a531e8069c390057a11f294cc3e89f8'
SOURCE_REVIEW = 'b9ddca95ab60760f7782bdb603b1d5f2eb46b82cea8698c808b6415633090e66'


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--parent', required=True)
    p.add_argument('--packet-manifest-sha256', required=True)
    a = p.parse_args()
    assert re.fullmatch(r'[0-9a-f]{40}', a.parent)
    assert re.fullmatch(r'[0-9a-f]{64}', a.packet_manifest_sha256)
    folder = ROOT/'q0-axis0-launch-v1'
    transport = ROOT/'q0-axis0-transport-v1'
    assert not folder.exists() and not transport.exists()
    packet, source = frozen(PACKET,a.packet_manifest_sha256), frozen(SOURCE,SOURCE_MANIFEST)
    req = json.loads(packet['helper-request.json']); source_inventory = json.loads(source['MANIFEST.json'])
    orig = json.loads((ROOT/SIGNED/'helper-request.json').read_bytes())
    assert req['pins'] == orig['pins']
    mods = req['modules']; names = [m['name'] for m in mods]
    assert names == [m['name'] for m in orig['modules']] + ['Q0Axis0Soundness35Review']
    assert [len(m['declarations']) for m in mods] == [23,7,7,6,11,10]
    assert len({n for m in mods for n in m['declarations']}) == 64
    obs = ROOT/'bridge-observations'/str(SIGNED_RUN)
    raw = (obs/'recovered/research-helper-receipt.json').read_bytes()
    rec = json.loads(raw); recovered = json.loads((obs/'recovered/receipt-readback.json').read_bytes())
    integrity = json.loads((obs/'artifact-integrity.json').read_bytes())
    assert meta(raw)['sha256'] == recovered['receipt_sha256'] == integrity['raw_receipt_sha256'] == SIGNED_RAW
    assert recovered['passed'] and integrity['integrity_passed'] and rec['helper_check_passed']
    assert rec['evidence_commit'] == 'a78be2d1a88df4fb667b658f2b2dcf30b2e5360e'
    assert rec['module_count'] == 5 and rec['theorem_count'] == integrity['axiom_report_count'] == 54
    ledger = {m['module']:m for m in rec['compile_ledger']['modules']}
    for m,old in zip(mods[:5],orig['modules']):
        data = packet[m['source']]; assert data == (ROOT/SIGNED/old['source']).read_bytes()
        assert len(data) == m['bytes'] and m['declarations'] == old['declarations']
        assert ledger[m['name']]['kernel_compile_success']
        assert meta(data)['sha256'] == m['sha256'] == ledger[m['name']]['source_sha256']
    m = mods[-1]; data = packet[m['source']]
    assert data == source['Q0Axis0Soundness35Review.lean'] and len(data) == m['bytes'] == 62238
    assert meta(data)['sha256'] == m['sha256'] == SOURCE_SHA
    assert m['declarations'] == source_inventory['all_theorems']
    assert data.splitlines()[0] == b'import SignedGateAssembly35Review'
    assert source_inventory['row_range_one_based_inclusive'] == [62339,62967]
    assert source_inventory['gate_index_range_zero_based_inclusive'] == [129,174]
    assert source_inventory['input_occurrences'] == 49 and source_inventory['distinct_boundary_variables'] == 43
    assert source_inventory['gate_clauses'] == 623 and source_inventory['units'] == 6
    assert meta(source['SOURCE-REVIEW.json'])['sha256'] == SOURCE_REVIEW
    closing = json.loads((ROOT/'Q0-AXIS0-V1-CLOSING-REVIEW.json').read_bytes())
    assert closing['closing_review_passed'] is True
    assert closing['packet_manifest_sha256'] == a.packet_manifest_sha256
    assert closing['launch_builder']['sha256'] == meta((ROOT/'prepare_q0_axis0_launch.py').read_bytes())['sha256']
    update = PREFIX+'/updates/q0-axis0-v1'; payload = {}
    def add(name, data):
        assert name not in payload and (name == WORKFLOW or name.startswith(PREFIX+'/'))
        assert '..' not in PurePosixPath(name).parts and not name.endswith(('.zip','.gz'))
        assert not re.search(r'Automation_[0-9a-f]{32}|BEGIN_FOREGROUND_[A-Za-z0-9]|ghp_[A-Za-z0-9]{20,}',data.decode())
        payload[name] = data
    for n, data in packet.items(): add(PREFIX+'/'+PACKET+'/'+n,data)
    add(WORKFLOW,packet['replay.yml'])
    for n, data in source.items(): add(update+'/source/'+n,data)
    for n in ['prepare_q0_axis0_launch.py','prepare_bridge_update.py','prepare_q0_completed_results.py',
              'Q0-AXIS0-SOUNDNESS-V1-SOURCE-REVIEW.json','Q0-AXIS0-V1-CLOSING-REVIEW.json',
              'pr120-merge-readback.json','NEXT-CONCRETE-NETWORK-PLAN.json']:
        add(update+'/'+n,(ROOT/n).read_bytes())
    add(update+'/STATUS.json',encoded({'recorded_at':datetime.now(timezone.utc).isoformat(),
        'kind':'check_exact_quadrant_signed_counter_soundness','parent_expected':a.parent,
        'packet':PACKET,'packet_manifest_sha256':a.packet_manifest_sha256,'source_sha256':SOURCE_SHA,
        'dependencies_accepted':5,'dependency_reports':54,'new_reports_required':10,
        'required_modules':6,'required_reports':64,'rows':[62339,62967],'gates':46,
        'interpretation':'One-way soundness: satisfying these exact 629 ordered clauses forces the sum over the 49 signed occurrences, including all repetitions, to be 25. The source awaits a real check; no converse or physical meaning is asserted.',
        'new_hosted_result_observed':False,'helper_check_passed':False,'official_checked':False,
        'full_root_accepted':False,'publication_ready':False,'state_control_or_target_lease_changed':False}))
    mp=update+'/MANIFEST.json';add(mp,encoded({'parent_expected':a.parent,'files':[{'path':n,**meta(d)} for n,d in sorted(payload.items())],'self_excluded':mp,'intended_all_paths_new':True}))
    folder.mkdir();transport.mkdir();entries=[];expected=[]
    for n,d in sorted(payload.items()):
        f=folder/n;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(d)
        entries.append({'path':n,'mode':'100644','type':'blob','content':d.decode()})
        expected.append({'path':n,'mode':'100644','type':'blob',**meta(d)})
    serialized=json.dumps(entries,ensure_ascii=False);chunks=[]
    for j,start in enumerate(range(0,len(serialized),500000)):
        n=f'tree-text-{j:03d}.jsonpart';(transport/n).write_text(serialized[start:start+500000]);chunks.append(n)
    index={'parent_expected':a.parent,'entries':len(entries),'text_entries':len(entries),'text_chunks':chunks,
           'blobs':[],'bytes':sum(x['bytes'] for x in expected),'manifest_sha256':meta(payload[mp])['sha256'],
           'packet_manifest_sha256':a.packet_manifest_sha256,'workflow_added':WORKFLOW,
           'intended_all_paths_new':True,'required_modules':6,'required_reports':64}
    (transport/'index.json').write_bytes(encoded(index));(transport/'readback-expected.json').write_bytes(encoded(expected))
    print(json.dumps({k:v for k,v in index.items() if k!='text_chunks'},indent=2))

if __name__ == '__main__':main()
