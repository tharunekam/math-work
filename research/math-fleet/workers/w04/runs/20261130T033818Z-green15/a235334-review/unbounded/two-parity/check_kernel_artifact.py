"""Check an authenticated unbounded-family run artifact against both frozen Lean files."""

import argparse
import hashlib
import json
import re
import zipfile
from pathlib import Path


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    for option in ('digest', 'run', 'head', 'job', 'artifact'):
        parser.add_argument('--' + option, required=True)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    assert digest(args.archive.read_bytes()) == args.digest
    stem = 'A235334OddFamily'
    expected = {stem+'.lean', stem+'Guard.lean', 'result.json', 'objects/'+stem+'.olean'}
    expected.update(k+ext for k in ('source','import-guard') for ext in ('.log','.time'))
    with zipfile.ZipFile(args.archive) as archive:
        assert len(archive.namelist()) == len(expected) and set(archive.namelist()) == expected
        files = {name: archive.read(name) for name in expected}
    receipt = json.loads(files['result.json'])
    assert str(receipt['run_id']) == args.run and receipt['run_head'] == args.head
    assert receipt['kernel_verified_odd_unbounded_family_H2'] is True and receipt['kernel_verified_admissible_odd_parameter_ratios_unbounded'] is True
    assert receipt['infinitely_many_simultaneously_prime_normalized_pairs_proved'] is False
    assert receipt['official_acceptance'] is False and receipt['unrestricted_H2_solved'] is False
    names = [stem+'.lean', stem+'Guard.lean']
    for filename, pin in zip(names, ['source_sha256','guard_sha256']):
        assert files[filename] == (root/filename).read_bytes()
        assert digest(files[filename]) == receipt[pin]
    allowed = {'Classical.choice','propext','Quot.sound'}
    guards = ['A235334Review.'+n for n in ['oddCofactorRatiosUnbounded','largerPrimeOfOddUnboundedFamily']]
    parsed = re.findall(r'#check \(_root_\.([\w.]+) :', files[names[1]].decode())
    assert parsed == guards
    rows = []
    for stage in receipt['stages']:
        k = stage['name']; log = files[k+'.log']; profile = files[k+'.time']
        assert k in ('source','import-guard') and stage['exit_code'] == 0
        assert stage['timeout_seconds'] == 300 and stage['elapsed_seconds'] < 300
        assert all(flag in stage['command'] for flag in ('lean','-j1','-DElab.async=false','-M10000'))
        assert stage['command'][-1] == (names[0] if k=='source' else names[1])
        assert ('-o' in stage['command'][stage['command'].index('lean')+1:]) == (k=='source')
        assert stage['log'] == dict(bytes=len(log),sha256=digest(log))
        assert stage['resources'] == dict(bytes=len(profile),sha256=digest(profile))
        assert b'Exit status: 0' in profile and not re.search(rb'sorryAx|Lean\.ofReduceBool|error:',log)
        audits = dict(re.findall(r"^'([^']+)' depends on axioms: \[([^\]]+)\]",log.decode(),re.M))
        for name in guards:
            assert set(audits[name].split(', ')) <= allowed
            assert name+' :' in log.decode()
        assert set(audits[guards[1]].split(', ')) == allowed
        rows.append(dict(name=k,elapsed_seconds=stage['elapsed_seconds'],max_rss_kib=int(re.search(rb'Maximum resident set size \(kbytes\): (\d+)',profile)[1]),proof_axioms={name:audits[name].split(', ') for name in guards},raw_log_sha256=digest(log)))
    assert [s['name'] for s in rows] == ['source','import-guard']
    objects = receipt['objects']; assert set(objects)=={stem+'.olean'}
    for name, info in objects.items():
        data=files['objects/'+name]; assert len(data)==info['bytes'] and digest(data)==info['sha256']
    report = dict(repository='tharunekam/open-math-agents', run=args.run, head=args.head, job=args.job,
                  artifact=args.artifact, archived_zip_sha256=args.digest, receipt_sha256=digest(files['result.json']),
                  source_sha256=receipt['source_sha256'], guard_sha256=receipt['guard_sha256'],
                  stages=rows, objects=objects, status='Both literal declarations kernel checked on source and fresh import',
                  unrestricted_H2_solved=False)
    args.output.write_text(json.dumps(report,indent=2)+'\n')
    print(digest(args.output.read_bytes()))


if __name__ == '__main__':
    main()
