"""Check the published canonical binding against the independently reconciled compact case run."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from zipfile import ZipFile

import compact_cases as cases
import compact_link as link
import compact_root_source as source
import review_compact as audit


def review(artifact, meta, run, output):
    link.root_pins()
    cases.verify_pins()
    case_dir=cases.HERE/f'compact-run-{link.RUN}'
    proof_batch=json.loads((case_dir/'verified-complete.json').read_bytes())
    inventory=json.loads((case_dir/'object-inventory.json').read_bytes())
    if (run['id']!=meta['workflow_run']['id'] or run['status']!='completed' or run['conclusion']!='success'
        or meta['name']!='w40-compact-canonical-'+meta['workflow_run']['head_sha']):
        raise ValueError('Expected the successful canonical-link workflow artifact')
    with ZipFile(artifact) as z,tempfile.TemporaryDirectory() as tmp:
        audit.verify_archive(z,meta,artifact)
        receipt=audit.read_json(z,'report/compact-root-receipt.json')
        restored=audit.read_json(z,'report/restore.json')
        pin=link.canonical_descriptor()
        if (receipt['run_id']!=link.RUN or receipt['case_revision']!=link.HEAD or receipt['statement']!=source.TARGET
            or receipt['canonical_module']!=source.CANON or receipt['leaf_count']!=95 or receipt['reflected_pairs']!=61
            or receipt['official_single_file_checker'] or [r['module'] for r in receipt['modules']]!=link.MODULES
            or cases.COMPILER not in receipt['lean_version']):
            raise ValueError('The declared target, module chain, or compiler differs')
        if (restored['run_id']!=link.RUN or restored['revision']!=link.HEAD or restored['base']['modules_verified']!=19
            or restored['base']['input_pairs_verified']!=95 or restored['final_index']['artifact_id']!=proof_batch['artifact_id']
            or restored['final_index']['index_sha256']!=proof_batch['index_sha256']
            or restored['final_index']['artifact_sha256']!='sha256:'+proof_batch['artifact_sha256']
            or restored['canonical']!={name:pin[name] for name in ['run','head_sha','artifact_id','artifact_sha256','archive_bytes']}):
            raise ValueError('Proof objects or original theorem provenance differ')
        for filename,expected in [('report/verified-cases.json',proof_batch['index_sha256']),('report/base.json',proof_batch['base_sha256']),
                                  ('canonical/prerequisite-receipt.json',pin['member_sha256']['canonical/prerequisite-receipt.json'])]:
            if audit.hash_bytes(z.read(filename))!=expected:
                raise ValueError(filename+' differs from previously checked source')
        if set(restored['objects'])!=set(inventory['cases']) or len(restored['objects'])!=95:
            raise ValueError('Not all 95 case archives were restored')
        independent=json.loads((case_dir/'index.json').read_bytes())
        for node,r in restored['objects'].items():
            expected=inventory['cases'][node]; case=independent['verified_cases'][node]
            with ZipFile(case_dir/'cases'/(node+'.zip')) as original:
                count=1+len(audit.read_json(original,'receipt.json').get('components',[]))
            if (r['object_artifact']!=expected['object_artifact_id'] or r['archive_sha256']!='sha256:'+expected['archive_sha256']
                or r['object_count']!=count or r['source_artifact']!=case['artifact_id'] or r['source_sha256']!='sha256:'+case['artifact_sha256']):
                raise ValueError(node+' disagrees with the independent case artifact and object archive metadata')
        generated=Path(tmp)
        source.render(generated)
        subprocess.run([sys.executable,cases.RESEARCH/'clustered/cover_inputs.py',generated/'CoverInputs.lean'],check=True)
        for row in receipt['modules']:
            cases.ensure_clean(row)
            name=row['module']+'.lean'
            if (z.read('report/'+name)!=(generated/name).read_bytes() or row['source_sha256']!=audit.file_hash(generated/name)):
                raise ValueError(name+' source hash or generated text differs')
        final=receipt['modules'][-1]
        if (final['stdout'].strip()!=link.AXIOMS or audit.hash_bytes(z.read('report/CompactCanonical.olean'))!=final['olean_sha256']):
            raise ValueError('Canonical theorem or printed axioms differ')
        output.mkdir(parents=True,exist_ok=True)
        for name in ['report/compact-root-receipt.json','report/restore.json','report/CompactCanonical.lean','report/CompactCanonical.olean']:
            (output/Path(name).name).write_bytes(z.read(name))
    summary={'canonical_link_run_id':run['id'],'link_revision':meta['workflow_run']['head_sha'],'conclusion':run['conclusion'],
             'url':f'https://github.com/{link.REPO}/actions/runs/{run["id"]}','artifact_id':meta['id'],
             'artifact_sha256':meta['digest'].removeprefix('sha256:'),'artifact_bytes':meta['size_in_bytes'],
             'case_run_id':link.RUN,'case_revision':link.HEAD,'case_index_sha256':proof_batch['index_sha256'],
             'case_object_archives_checked':95,'case_proof_objects_checked':sum(r['object_count'] for r in restored['objects'].values()),
             'reflected_unit_pairs':61,'statement':source.TARGET,'axiom_audit':final['stdout'].strip(),
             'lean_version':receipt['lean_version'],'canonical_olean_sha256':final['olean_sha256'],
             'canonical_source_sha256':final['source_sha256'],'final_link_seconds':final['elapsed_seconds'],
             'official_single_file_checker':False}
    cases.dump(output/'github-artifact.json',summary)
    return summary


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ['artifact','metadata','run','output']:parser.add_argument(name,type=Path)
    args=parser.parse_args()
    print(json.dumps(review(args.artifact,json.loads(args.metadata.read_bytes()),json.loads(args.run.read_bytes()),args.output),indent=2))
