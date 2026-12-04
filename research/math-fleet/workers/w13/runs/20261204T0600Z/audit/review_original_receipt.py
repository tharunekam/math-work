#!/usr/bin/env python3
"""Independently bind an original Actions ZIP to its packet, run, and verifier."""
import argparse
import hashlib
import importlib.util
import json
import re
import sys
import zipfile
from pathlib import Path

sys.dont_write_bytecode = True


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def review(args):
    verified_driver = args.packet / 'verify.py'
    require(digest(verified_driver.read_bytes()) == '8408b903d1314c08a8409f139ac04570333fad48241a39368370bf3dfab471c4', 'unreviewed driver hash')
    spec = importlib.util.spec_from_file_location('original_reviewed_driver', verified_driver)
    driver = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(driver)
    with zipfile.ZipFile(args.artifact) as archive:
        members = [i for i in archive.infolist() if not i.is_dir()]
        require(len(members) <= 300 and sum(i.file_size for i in members) <= 500_000_000, 'unexpected receipt size')
        names = [i.filename for i in members]
        require(len(names) == len(set(names)), 'duplicate receipt entry')
        require(all(not Path(n).is_absolute() and '..' not in Path(n).parts for n in names), 'invalid member path')
        require('SHA256SUMS' in names and 'result.json' in names, 'missing original receipt files')
        read = archive.read
        checks = {}
        for line in read('SHA256SUMS').decode().splitlines():
            m = re.fullmatch(r'([0-9a-f]{64})  (.+)', line)
            require(m is not None, 'invalid original checksum row')
            h, name = m.groups()
            require(name not in checks, 'duplicate checksum entry')
            checks[name] = h
        require(set(checks) == set(names) - {'SHA256SUMS'}, 'receipt member inventory differs')
        for name,h in checks.items():
            require(digest(read(name)) == h, 'receipt digest mismatch: ' + name)
        json_file = lambda name: json.loads(read(name))
        require(read('request.json') == (args.packet/'request.json').read_bytes(), 'request bytes differ')
        require(read('verify.py') == verified_driver.read_bytes(), 'driver bytes differ')
        request = json_file('request.json')
        driver.validate_request(request)
        result = json_file('result.json')
        require(result['evidence_commit'] == args.evidence_commit and result['github_sha'] == args.evidence_commit, 'wrong evidence commit')
        require(str(result['github_run_id']) == str(args.run_id), 'wrong run ID')
        for key in ['checker_commit','formal_commit','target_id','proof_sha256']:
            require(result[key] == request[key], 'wrong result/request binding: ' + key)
        original = {r['path']:r for r in json_file('inputs-before.json')}
        staged = {r['path']:r for r in json_file('staged-inputs-after.json')}
        require(set(original) == {r['input_path'] for r in request['inputs']}, 'input-before inventory differs')
        require(set(staged) == {r['path'] for r in request['inputs']}, 'staged input inventory differs')
        for row in request['inputs']:
            data = read(row['input_path'])
            require(data == (args.packet / row['input_path']).read_bytes(), 'archived input bytes differ')
            actual = {'sha256':digest(data),'bytes':len(data),'git_blob':driver.git_blob(data)}
            for key,value in actual.items():
                require(row[key] == original[row['input_path']][key] == staged[row['path']][key] == value, 'input identity differs: ' + row['path'])
        before = json_file('checker-before.json')
        require(before == json_file('checker-after.json'), 'checker identity changed')
        require({r['path']:r['git_blob'] for r in before} == {r['path']:r['git_blob'] for r in request['trusted_checker_files']}, 'checker policy inventory differs')
        runtime = json_file('runtime-before.json')
        require(runtime == json_file('runtime-after.json'), 'installed runtime changed')
        require(runtime == {'formal_commit':request['formal_commit'],'lake_manifest_sha256':request['runtime']['lake_manifest_sha256'],'packages':request['runtime']['packages']}, 'runtime pin differs')
        version = read('lean-version.stdout.log').decode().strip()
        compiler = json_file('compiler.json')
        require(version == compiler['version'] and request['runtime']['lean_compiler_commit'][:8] in version and request['runtime']['lean_toolchain'].rsplit(':v',1)[-1] in version, 'Lean identity differs')
        invocation = json_file('official-check.invocation.json')
        require(len(invocation['argv']) == 4 and invocation['argv'][:3] == ['bash','tools/check.sh',request['expected_lint']['file']] and Path(invocation['argv'][3]).name == 'verdict.json', 'official command differs')
        require(invocation['exit_code'] == result['official_checker_exit_code'] == 0 and not invocation['timed_out'], 'official checker did not exit cleanly')
        verdict = json_file('verdict.json')
        axioms = driver.accepted_axioms(verdict,request['expected_lint'],invocation['exit_code'])
        require(result['status'] == 'official_checked' and result['official_checked'] is True, 'driver did not record acceptance')
        require(result['axioms'] == axioms and result['verdict_sha256'] == checks['verdict.json'], 'final axiom/digest binding differs')
        return {'status':'independently_reviewed_original_official_receipt','existing_pr':request['publication']['pull_request'],
                'run_id':str(args.run_id),'evidence_commit':args.evidence_commit,'checker_commit':request['checker_commit'],
                'formal_commit':request['formal_commit'],'proof_sha256':request['proof_sha256'],'target':request['expected_lint']['target'],
                'theorem':request['expected_lint']['theorem'],'axioms':axioms,'compiler':compiler,'official_command':invocation,
                'verdict_sha256':checks['verdict.json'],'artifact_sha256':digest(args.artifact.read_bytes()),
                'original_checksum_entries_verified':len(checks),'official_verdict':verdict['verdict'],
                'upstream_merged':False,'new_checker_execution':False}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--artifact',type=Path,required=True)
    p.add_argument('--packet',type=Path,required=True)
    p.add_argument('--evidence-commit',required=True)
    p.add_argument('--run-id',required=True)
    p.add_argument('--output',type=Path)
    a=p.parse_args()
    try:
        record=review(a)
    except Exception as error:
        record={'status':'original_receipt_not_accepted','error':str(error)}
    rendered=json.dumps(record,indent=2,sort_keys=True)+'\n'
    if a.output:
        a.output.write_text(rendered)
    print(rendered,end='')
    return 0 if record['status']=='independently_reviewed_original_official_receipt' else 1


if __name__=='__main__':
    raise SystemExit(main())
