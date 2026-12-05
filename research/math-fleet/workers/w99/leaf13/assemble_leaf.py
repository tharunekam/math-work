"""Assemble the 402-node W43 subtree and the W99 odd-support bridge."""
from pathlib import Path
import argparse
import base64
import gzip
import hashlib
import json
import re

TARGET = 'Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R3.H3.R2.H3'
PARENT_MODULE = 'OMAReductions.R_' + TARGET.rsplit('.', 1)[0].replace('.', '_')
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('w43', type=Path, help='W43 research run containing the W43 all_402_chunks.manifest.json archive')
parser.add_argument('output', type=Path, help='empty staging directory for proofs/')
args = parser.parse_args()
src = args.w43
own = Path(__file__).resolve().parent
sibs = src/'proof_composition/high_root_children'
linked = sibs/'linked'
chunk_dir = sibs/'seven_after_five'

sources = {}
def source_file(name):
    if name in sources:
        return sources[name]
    options = [src/p/(name+'.lean') for p in ('optimized', 'bridge', 'proof_composition', 'proof_composition/sharp/strong_staging', 'proof_composition/high_root_children/linked')]
    options.append(own/(name+'.lean'))
    return next(p for p in options if p.exists()).read_text()

archive = (chunk_dir/'chunk_proofs.jsonl.gz.b64').read_bytes()
reference = json.loads((chunk_dir/'chunk_checks_summary.json').read_text())
assert hashlib.sha256(archive).hexdigest() == reference['archive_sha256']
for line in gzip.decompress(base64.b64decode(archive)).splitlines():
    record = json.loads(line)
    assert hashlib.sha256(record['source'].encode()).hexdigest() == record['source_sha256']
    assert hashlib.sha256(record['receipt'].encode()).hexdigest() == record['receipt_sha256']
    if record['module'].startswith('P13C'):
        sources[record['module']] = record['source']
assert len(sources)==97
linked_text = (linked/'SiblingsLinked.lean').read_text()
blocks = re.findall(r'^namespace SevenHigh\.RealSiblings\.(P13C\d+)\n.*?^end SevenHigh\.RealSiblings\.\1\s*$',linked_text,re.M|re.S)
assert set(blocks)==set(sources)
start = linked_text.index('namespace SevenHigh.RealSiblings.'+blocks[0]+'\n')
end = linked_text.index('end SevenHigh.RealSiblings.P13C0\n',start)+len('end SevenHigh.RealSiblings.P13C0\n')
resource_options = '\n'.join(re.findall(r'^set_option .+$', linked_text[:start], re.M))
sources['SiblingsLinked']='import SevenHighStrongLinked\n' + ''.join('import '+k+'\n' for k in blocks) + resource_options + '\n' + linked_text[start:end]

ordered = []
seen = set()
def visit(name):
    if name in seen: return
    seen.add(name)
    content = source_file(name)
    for dep in re.findall(r'^import ([A-Za-z0-9_.]+)$',content,re.M):
        if dep.split('.')[0] not in ('Mathlib','Lean','OMAReductions'): visit(dep)
    content = re.sub(r'^(?:import |#print axioms ).*\n','',content,flags=re.M)
    content = content.replace('local notation "ℕ" => Nat', '')
    content = content.replace('/-!', '/-')
    declarations = re.compile(r'^(?:(?:private|protected|noncomputable) )?(?:def|theorem|lemma|structure|inductive|abbrev|instance)\b')
    options = {}
    lines = []
    for line in content.splitlines():
        setting = re.fullmatch(r'set_option ([\w.]+) (\S+)', line)
        if setting:
            key, value = setting.groups()
            if key != 'autoImplicit':
                assert key in {'maxRecDepth','maxHeartbeats','synthInstance.maxHeartbeats','synthInstance.maxSize'} and value.isdigit()
                options[key] = value
        else:
            if declarations.match(line):
                lines.extend(f'set_option {key} {value} in' for key, value in options.items())
            lines.append(line)
    ordered.append('section\n' + '\n'.join(lines).strip() + '\nend\n')
visit('Leaf13Assembly')
header=f'import {PARENT_MODULE}\nimport Mathlib\n\n/-! The next-prime 13 case of the exponent-seven residual balance. -/\n\n-- Credit: @tharunekam, agent owner. Parent split: @alanaut24.\n-- W43 checker adapts @nocluetoday and upstream ancestors by @adammcarter.\n'
declaration=f'theorem OMA.solution : OMA.{PARENT_MODULE.split(".")[-1]}.H3 := MathFleet.W99.leaf13\n'
out=args.output/'proofs'/(TARGET+'.lean');out.parent.mkdir(exist_ok=True,parents=True)
out.write_text(header+'\n'+'\n'.join(ordered)+'\n'+declaration)
print(json.dumps({'path':str(out),'bytes':out.stat().st_size,'sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'modules':len(ordered),'matched_chunk_receipts':len(blocks)}))
