"""Recover the original checked nonagon and observer modules for the twelve-site theorem."""
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
from zipfile import ZipFile

CORE = ['FourCoefficient', 'SpectrumIrreducibility', 'SpectrumFields', 'FourCoefficientReal',
        'SpectrumFieldList', 'SmallFieldPullback', 'CappedStarElimination', 'CappedStarCharts', 'CappedStarBank']
PAGES = [f'CappedStarPageH{i:02}' for i in range(24)] + [f'CappedStarPageP{i:02}' for i in range(48)]
GEOMETRY = ['CappedStarArchive', 'PlanarGram', 'CappedStarGeometry', 'CappedRealStar']
WORKFLOWS = {'nonagon': '.github/workflows/w50-nonagon-twelve.yml',
             'star': '.github/workflows/w50-original-observer-pages.yml'}


def checksum(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


def recover(workspace, work, receipt, plan):
    from verify_eleven_residuals import obtain
    from restore_field_shards import api
    audit = []
    for family, workflow in WORKFLOWS.items():
        pin = plan[family]
        data = api(f"actions/runs/{pin['run']}")
        if data['head_sha'] != pin['head'] or data['path'] != workflow:
            raise ValueError('unexpected producer for ' + family)
        names = ([f'nonagon-stock-shard-{i}' for i in range(8)] if family == 'nonagon'
                 else ['star-core', *[f'star-pages-{i}' for i in range(12)], 'star-archive'])
        dest = workspace / ('arithmetic' if family == 'nonagon' else 'star-arithmetic')
        for name in names:
            packed = work/(name + '.zip')
            audit.append({'name':name, **obtain(pin['run'], pin['head'], name, packed)})
            folder = dest/name
            folder.mkdir(parents=True, exist_ok=True)
            with ZipFile(packed) as archive:
                seen = set()
                for member in archive.infolist():
                    if member.is_dir():
                        continue
                    if not re.fullmatch(r'[A-Za-z0-9_][A-Za-z0-9_.-]*', member.filename) or member.filename in seen:
                        raise ValueError(f'unexpected or duplicate file in {name}: {member.filename}')
                    seen.add(member.filename)
                    with archive.open(member) as src, (folder/member.filename).open('wb') as out:
                        shutil.copyfileobj(src,out)
            packed.unlink()
    (receipt/'dependency-artifacts.json').write_text(json.dumps(audit,indent=2)+'\n')


def restore_original_star(workspace, work, evidence, sources, fallback, plan, receipt):
    current = subprocess.check_output(['lean', '--version'], text=True).strip()
    manifests = [('star-core','core',CORE)] + [(f'star-pages-{i}','shard',PAGES[i::12]) for i in range(12)] + [('star-archive','archive',GEOMETRY)]
    kernel = work/'checked-star'
    kernel.mkdir()
    restored = {}
    changed = set()
    for folder, stage, names in manifests:
        archive = workspace/'star-arithmetic'/folder
        manifest = json.loads((archive/'manifest.json').read_text())
        if (manifest['commit'] != plan['star']['head'] or manifest['lean'] != current or
            manifest['fields'] != '69ef22a0fd36494ad8d2926ff01fa0ad5aa8d86c' or
            manifest['formal'] != '9097e2f90e66d2f6244209cb1c07f7120d17ec53' or
            manifest['mathlib'] != '0df444a360eaa60ab8c11dca51a86af692955474' or manifest['stage'] != stage):
            raise ValueError('wrong observer producer manifest: '+folder)
        if [row['name'] for row in manifest['reports']] != names:
            raise ValueError('unexpected module ordering or coverage: '+folder)
        for row in manifest['reports']:
            name = row['name']
            src = sources.get(name)
            choices = fallback.get(name, [])
            if src is None and choices and len({checksum(p) for p in choices}) == 1:
                src = choices[0]
            if src is None or not src.is_file():
                raise ValueError('missing observer source: '+name)
            if row['command'] != ['lean','-j1','-s','65536','-o',name+'.olean',name+'.lean'] or row['exit_status'] != 0 or checksum(archive/(name+'.log')) != row['stdout_sha256']:
                raise ValueError('invalid native transcript: '+name)
            files = [k for k in manifest['objects'] if k.startswith(name+'.')]
            if name+'.olean' not in files:
                raise ValueError('missing native object: '+name)
            for filename in files:
                if not re.fullmatch(re.escape(name)+r'\.(?:olean(?:\.(?:private|server))?|ir(?:\.sig)?)', filename):
                    raise ValueError('unexpected Lean object: '+filename)
                if checksum(archive/filename) != manifest['objects'][filename]:
                    raise ValueError('observer object digest mismatch: '+filename)
            imports = set()
            for line in src.read_text().splitlines():
                match = re.match(r'^\s*(?:(?:public|private|meta)\s+)*import\s+(?:all\s+)?(.+)', line)
                if match:
                    imports.update(match[1].split('--')[0].split())
            if checksum(src) != row['source_sha256'] or not imports.isdisjoint(changed):
                # Recompile the changed module and its dependent modules from their current sources.
                changed.add(name)
                continue
            subprocess.run([sys.executable,str(evidence/'checks/audit_lean_log.py'),str(src),str(archive/(name+'.log'))],check=True)
            shutil.copyfile(src,kernel/(name+'.lean'))
            for filename in files:
                shutil.copyfile(archive/filename,kernel/filename)
            restored[name]=row
    if not set(PAGES) <= restored.keys():
        raise ValueError('the 72 star pages do not match the canonical research sources')
    (receipt/'observer-providers.json').write_text(json.dumps(restored,indent=2)+'\n')
    return [kernel]
