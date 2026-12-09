"""Remove the heavy table import while retaining the exact 31 closed arithmetic goals and their definitions."""
from pathlib import Path
import hashlib,re,sys
src,checks,out=map(Path,sys.argv[1:4])
b=src.read_bytes()
assert hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()=='57ec64549092a7f45ca561e0f061eb84990d7d0f'
lines=b.decode().splitlines()
required={'fastBit','stride','walk','headMasks','prefixMod','prefixMasks','restMasks','residues'}
decl=re.compile(r'^(?:private )?def ([A-Za-z]\w*)\b')
parts=['import Init','set_option maxRecDepth 100000','set_option maxHeartbeats 160000000','namespace SierpinskiBitmapRange17']
seen=set()
for i,line in enumerate(lines):
    m=decl.match(line)
    if not m or (m[1] not in required and not re.fullmatch(r'fusedPart\d+',m[1])):continue
    seen.add(m[1])
    body=[line]
    j=i+1
    while j<len(lines) and lines[j].startswith('  '):
        body.append(lines[j])
        j+=1
    parts.extend(body+[''])
assert seen==required|{'fusedPart'+str(i) for i in range(135)}
parts.append('end SierpinskiBitmapRange17')
coverage=checks.read_text().splitlines()
parts.extend(coverage[coverage.index('namespace NumericalCoverage'):])
out.write_text('\n'.join(parts).replace('ℕ','Nat')+'\n')

