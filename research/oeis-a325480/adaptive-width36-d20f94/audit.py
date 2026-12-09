"""Build the seed-25 axiom audit or validate a previously completed native audit."""
from hashlib import sha256
import json
from pathlib import Path
import re

STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
NS = 'A325480Modular.AnchorCertificate.'
FINAL = NS + 'checkedAdaptiveSeed25'


def claims(manifest, data_only):
    names = [g['data'].removesuffix('Data') + '.Owner36FullChecks.allAuthentic'
             for g in manifest['groups']]
    if not data_only:
        names += [NS + f"adaptive_25_span_{g['lo']}_{g['hi']}" for g in manifest['groups']]
        names.append(FINAL)
    return names


def prepare(base, data_only):
    manifest = json.loads((base/'adaptive-seed-25.json').read_text())
    module = 'Seed25DataAudit' if data_only else 'Seed25Audit'
    imports = [g['data'] for g in manifest['groups']] if data_only else ['Owner36AdaptiveSeed25']
    names = claims(manifest, data_only)
    lines = ['import ' + name for name in imports] + ['']
    lines += ['#print axioms ' + name for name in names]
    data = ('\n'.join(lines)+'\n').encode()
    (base/'sources'/(module+'.lean')).write_bytes(data)
    return module, sha256(data).hexdigest(), names


def validate(output, names):
    records = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", output)
    if len(records) != len(names) or [r[0] for r in records] != names:
        raise ValueError('Expected a unique axiom audit for every named declaration, in order')
    result = {name: [a.strip() for a in s.split(',') if a.strip()] for name,s in records}
    for name, values in result.items():
        if set(values) - STANDARD:
            raise ValueError(f'Unexpected axiom for {name}: {values}')
    return result


def run(base, data_only, memory):
    from native import run_one
    module, digest, names = prepare(base, data_only)
    run_one(module, base, {module: digest}, memory)
    j = json.loads((base/'raw'/(module+'.json')).read_bytes())
    result = validate(j['stages'][0]['output'], names)
    (base/'raw'/(module+'.axioms.json')).write_text(json.dumps(result,indent=2)+'\n')


if __name__ == '__main__':
    import argparse
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('directory',type=Path)
    cli.add_argument('--data-only',action='store_true')
    cli.add_argument('--memory',type=int,default=3500)
    args = cli.parse_args()
    run(args.directory.resolve(),args.data_only,args.memory)
