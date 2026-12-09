"""Validate the exact seed-25 objects, direct dependency hashes, raw logs and axiom audits."""
from hashlib import sha256
import argparse
import json
from pathlib import Path
import re
from audit import claims, validate
from check_sources import summarize

LEAN = '819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
MATHLIB = '0df444a360eaa60ab8c11dca51a86af692955474'
ORACLE = '508d958840cd65f226ff28de9fa447854681d8794387cb6e1d13bb6c9f3e5e39'


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def assemble(base, data_only, dependencies):
    scope = summarize(base/'sources', base/'adaptive-seed-25.json', base/'adaptive-seed-25.tar.gz')
    groups = scope['groups']
    manifest = json.loads((base/'adaptive-seed-25.json').read_bytes())
    audit = 'Seed25DataAudit' if data_only else 'Seed25Audit'
    names = [g['data'] for g in groups]
    if not data_only:
        names += [g['result'] for g in groups] + ['Owner36AdaptiveSeed25']
    names.append(audit)
    assert digest(dependencies/'Owner36CofactorOracle.olean') == ORACLE
    records = []
    for mod in names:
        src = base/'sources'/(mod+'.lean')
        receipt = json.loads((base/'raw'/(mod+'.json')).read_bytes())
        obj = base/'build'/(mod+'.olean')
        assert receipt['complete'] and receipt['module'] == mod and obj.is_file()
        assert digest(src) == receipt['source_sha256'] == digest(base/'build'/src.name)
        assert digest(obj) == receipt['object_sha256']
        direct = {}
        for imported in re.findall(r'^import (\w+(?:\.\w+)*)\s*$',src.read_text(),re.M):
            name = Path(*imported.split('.')).with_suffix('.olean')
            p = base/'build'/name if (base/'build'/name).is_file() else dependencies/name
            direct[imported] = digest(p)
        assert direct
        stages = receipt['stages']
        assert [s['stage'] for s in stages] == ['compiler','kernel']
        for s in stages:
            raw = base/'raw'/(mod+'.'+s['stage']+'.log')
            assert s['exit'] == 0 and digest(raw) == s['log_sha256']
            assert s['output'].encode() == raw.read_bytes() and 'sorryAx' not in s['output']
        assert stages[1]['output'].strip() == 'replaying '+mod
        assert stages[1]['argv'] == ['leanchecker','-v',mod]
        assert stages[0]['argv'][:3] == ['lean','--root=.','-j1']
        assert stages[0]['argv'][4:] == ['-DElab.async=false','-DwarningAsError=true','-o',mod+'.olean',mod+'.lean']
        receipt['direct_objects_sha256'] = direct
        records.append(receipt)
    axioms = validate(records[-1]['stages'][0]['output'],claims(manifest,data_only))
    return {'purpose': 'dictionary authentication' if data_only else 'seed 25 coverage',
            'original_worker': 'w9061626', 'session': 'sess-20261208-2247-d20f94',
            'original_commit':scope['worker'], 'archive_sha256':scope['archive_sha256'],
            'lean':LEAN,'mathlib':MATHLIB,'source_count':len(scope['source_sha256']),
            'group_count':len(groups),'nodes':scope['nodes'],'positions':scope['offsets'],
            'arithmetic_totals':{k:sum(g['arithmetic'][k] for g in manifest['groups']) for k in
                ['rank_fields','normalizations','mask_rows','mask_bits']},
            'checked_modules':records, 'axioms':axioms}


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory',type=Path)
    cli.add_argument('dependencies',type=Path)
    cli.add_argument('--data-only',action='store_true')
    a=cli.parse_args()
    print(json.dumps(assemble(a.directory,a.data_only,a.dependencies),indent=2))
