"""Grade original field and quota declarations and their exact compatibility in stock Lean."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys

root, work, receipt = map(Path, sys.argv[1:4])
shard = int(sys.argv[4])
assert 0 <= shard < 4
work.mkdir()
receipt.mkdir()
cert = root / 'certificates' / 'eleven-core'
links = sorted((cert / 'table-links').glob('FieldTableLink*.lean'))
assert len(links) == 20
links = links[shard * 5 : shard * 5 + 5]
commit = subprocess.check_output(['git', 'rev-parse', 'HEAD'], text=True).strip()
version = subprocess.check_output(['lean', '--version'], text=True).strip()
assert '4.33.1' in version and '819816b2' in version, version
sources = [root / 'finite' / (name + '.lean') for name in ('FourCoefficient', 'FieldSpoke', 'FieldQuota', 'FieldTables', 'FieldSpokeAnchorCover')]
imports = sorted({s for link in links for s in re.findall(r'^import (Field(?:Quota|Spoke)Page\d+)$', link.read_text(), re.M)})
for name in imports:
    folder = 'quota-lean' if name.startswith('FieldQuota') else 'spoke-lean'
    sources.append(cert / folder / (name + '.lean'))
sources += links
audit = []
for source in sources[5:]:
    if source in links:
        continue
    data = source.read_text()
    namespace = re.search(r'^namespace (\S+)$', data, re.M)[1]
    for theorem in re.findall(r'^theorem (\w+_(?:covered|checked))\s*:', data, re.M):
        audit.append(namespace + '.' + theorem)
audit_file = work / 'OriginalTableAxioms.lean'
audit_file.write_text(''.join('import '+m+'\n' for m in imports) + '\n' +
                      ''.join('#print axioms '+s+'\n' for s in audit))
assert audit
for source in sources:
    shutil.copyfile(source, work / source.name)
sources.append(audit_file)
reports = []
for source in sources:
    cmd = ['lean','-j1','-s','65536','-o',source.stem+'.olean',source.name]
    result = subprocess.run(cmd, cwd=work, env={**os.environ, 'LEAN_PATH': '.'},
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    output = result.stdout
    text = source.read_text()
    ax = [line for line in output.splitlines() if 'depends on axioms:' in line or
          'does not depend on any axioms' in line]
    checked = len(ax) == text.count('#print axioms') and all(
        'sorryAx' not in line and ('depends on axioms:' not in line or
        {x.strip() for x in line.partition('depends on axioms:')[2].strip().strip('[]').split(',')}
        <= {'propext','Quot.sound','Classical.choice'}) for line in ax)
    checked = checked and not any(s in output for s in ['error:','warning:','sorryAx'])
    info = dict(source=str(source), source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                research_commit=commit, lean=version, command=cmd, exit_status=result.returncode,
                stdout=output, axioms_reports=len(ax), clean=checked and result.returncode == 0)
    (receipt / (source.stem+'.json')).write_text(json.dumps(info,indent=2)+'\n')
    print(source.name, result.returncode, output, flush=True)
    if not info['clean']:
        raise SystemExit(1)
    reports.append({'module': source.stem, 'printed': len(ax)})
(receipt/'summary.json').write_text(json.dumps(dict(shard=shard, modules=reports,
    direct_original_declarations=len(audit), link_theorems=sum(x.read_text().count('theorem linked_') for x in links),
    anchor_theorems=sum(x.read_text().count('theorem anchors_') for x in links)),indent=2)+'\n')
