"""Restore the original signed release bytes and record the exact native executable."""
from hashlib import sha1, sha256
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

root = Path(os.environ['GITHUB_WORKSPACE'])
path = root / 'native-loader/research/math-fleet/workers/w843/late-primes/admissible-components/review/windows/check.py'
if subprocess.check_output(['git','-C',str(root/'native-loader'),'rev-parse','HEAD'],text=True).strip()!='4242bf1879c6f38bc3a3e2f9ce9e295429f1c2cf':
    raise ValueError('loader revision differs')
raw = path.read_bytes()
if sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()!='8c0b8fb00eb8392100d37c716d3695d96b1bbb6f':
    raise ValueError('loader blob differs')
spec = importlib.util.spec_from_file_location('w843_original_windows_asset', path)
loader = importlib.util.module_from_spec(spec)
spec.loader.exec_module(loader)
loader.TEMP.mkdir(parents=True, exist_ok=True)
lean = loader.toolchain()
version = subprocess.check_output([str(lean),'--version'],text=True).strip()
if '4.33.1' not in version or loader.KERNEL not in version or loader.ASSET['sha256']!='c39360867edfff6b090f20c16e18581c969ce839b71e813d76022ec04ec73e4d':
    raise ValueError('incorrect native distribution')
record={'lean':str(lean),'sha256':sha256(lean.read_bytes()).hexdigest(),'version':version,'asset':loader.ASSET,'worker':os.environ['GITHUB_SHA']}
(root/'verified-native-asset.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf-8',newline='\n')
with open(os.environ['GITHUB_PATH'],'a',encoding='utf-8') as target:
    print(lean.parent,file=target)
print(json.dumps(record),flush=True)
