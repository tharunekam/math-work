from pathlib import Path
import re
import sys
p=Path(__file__).resolve().parent
src=(p/'NativeSigned256Trace.lean').read_text()
prefix,main=src.split('/-- The 109 original',1)
prefix=prefix.split('set_option maxRecDepth 8192\n',1)[1].strip()
matches=list(re.finditer(r'^private theorem correct_[A-Z]_\d+ :[^\n]*\n',prefix+'\n',re.MULTILINE))
assert len(matches)==14
chunks=[];off=0
for m in matches:
    chunks.append(prefix[off:m.end()].strip())
    off=m.end()
chunks.append(prefix[off:].strip())
for i,data in enumerate(chunks):
    mod='SignedJoinTrace' if i==0 else f'NativeSigned256Part{i-1}'
    text=(f'import {mod}\n\nnamespace W102.NativeSigned256.Data\n'
      'open PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace\n'
      'set_option maxRecDepth 8192\n\n'+data.replace('private ','')+'\n\nend W102.NativeSigned256.Data\n')
    (p/f'NativeSigned256Part{i}.lean').write_text(text)
main=(f'import NativeSigned256Part{len(chunks)-1}\n\n'
     'namespace W102.NativeSigned256\n'
     'open W102.NativeSigned256.Data PlaneTranslateCertificate PlaneTranslateCertificate.SignedJoinTrace\n'
     'set_option maxRecDepth 8192\n\n/-- The 109 original'+main)
(p/'NativeSigned256NoChoice.lean').write_text(main)
