"""Authenticate the independently launched, byte-bound physical C00 checker."""
import base64
import json
import re
from urllib.parse import quote

from integrated import api, need

BRANCH = 'research/math-fleet/w113'
ROOT = 'research/math-fleet/workers/w113/release/physical'
WORKFLOW = '.github/workflows/w113-early-c00-official.yml'
PREFIX = 'w113-early-c00-lane-'


def document(path, revision):
    obj = api(f'/contents/{ROOT}/{path}?ref={quote(revision, safe="")}')
    need(obj['type'] == 'file' and obj['encoding'] == 'base64', 'invalid early C00 record')
    return json.loads(base64.b64decode(obj['content']))


def run_status(record):
    live = api(f'/actions/runs/{record["run"]}')
    need(live['id'] == record['run'] and live['head_sha'] == record['head'] and
         live['path'] == WORKFLOW and live['event'] == 'push' and live['head_branch'] == BRANCH and
         live['repository']['full_name'] == 'tharunekam/math-work', 'foreign early C00 checker run')
    return live['status']


def registered():
    record = document('early-c00-producer.json', BRANCH)
    need(isinstance(record['run'], int) and record['run'] > 0 and
         re.fullmatch('[0-9a-f]{40}', record['head']) and
         re.fullmatch('[0-9a-f]{40}', record['package_commit']) and
         re.fullmatch('[0-9a-f]{64}', record['archive_sha256']), 'malformed early C00 producer')
    request = document('early-c00-request.json', record['head'])
    need(all(request[k] == record[k] for k in ('package_commit','archive_sha256','cases')),
         'early C00 producer differs from its immutable launch request')
    run_status(record)
    return record


def bind(record, manifest):
    case_hashes = {r['file']: manifest['files'][r['file']] for r in manifest['physical_cases']}
    need(manifest['region'] == 0 and manifest['sha256'] == record['archive_sha256'] and
         len(case_hashes) == len(manifest['physical_cases']) == record['cases'],
         'early C00 package differs from the canonical final physical source')
    return dict(record, targets=case_hashes)


def source_run(record):
    return record['run'], record['head'], PREFIX
