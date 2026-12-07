"""Archive an original-source proof shard only when its five terminal pages passed."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path

build, receipt = map(Path, sys.argv[1:3])
shard = int(sys.argv[3])
if not 0 <= shard < 4:
    raise ValueError('invalid shard')
pages = [f'FieldExcludedPage{k:02}' for k in range(5*shard,5*shard+5)]
digest = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
inputs = set()
for datafile in sorted(receipt.glob('*.json')):
    data = json.loads(datafile.read_text())
    if not isinstance(data, dict) or 'source_sha256' not in data:
        continue
    name = datafile.stem
    source = build / (name+'.lean')
    if not source.is_file() or digest(source) != data['source_sha256'] or data['exit_status'] != 0 or not data['clean']:
        raise RuntimeError('missing verified input for '+name)
    inputs.add(name)
if not all(p in inputs for p in pages):
    raise RuntimeError('missing terminal grade')
inputs.add('OMAStatements/S_erdos_132')
payload = {}
for name in sorted(inputs):
    source = build/(name+'.lean')
    obj = build/(name+'.olean')
    if not source.is_file() or not obj.is_file():
        raise RuntimeError('missing source or object for '+name)
    for f in [source, obj, *sorted(obj.parent.glob(obj.name+'.*')), build/(name+'.ir')]:
        if f.is_file():
            payload[str(f.relative_to(build))] = digest(f)
manifest = {'shard':shard,'pages':pages,'source':(receipt/'source.txt').read_text().strip(),
            'formal':(receipt/'formal-project.txt').read_text().strip(),
            'upstream':(receipt/'upstream.txt').read_text().strip(),
            'certificate_prerequisites':(receipt/'certificates-base.txt').read_text().strip(),
            'files':payload}
(receipt/'original-shard-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
names=receipt/'original-shard-files.txt'
names.write_text('\n'.join(sorted(payload))+'\n')
subprocess.run(['tar','--zstd','-cf',str((receipt/'original-shard.tar.zst').resolve()),
                '-C',str(build.resolve()),'-T',str(names.resolve())],check=True)
