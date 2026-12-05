"""Reconstruct all three geometric RUP proofs and the reduction using the archived ordinary LRATs."""
import argparse
import filecmp
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

scripts=Path(__file__).resolve().parent
p=argparse.ArgumentParser(description=__doc__)
for key in ['worker','w93','oma','checker','out']:
    p.add_argument('--'+key,required=True,type=Path)
p.add_argument('--trace-dir',type=Path,default=scripts.parent/'traces')
a=p.parse_args();worker=a.worker.resolve();w93=a.w93.resolve();oma=a.oma.resolve();checker=a.checker.resolve()
expected={'H1':'98c61b6ca9d854a1b541225cfe0811ea8f440cebb1686ee73fc770cdd9e7f661',
          'H2':'3e5466568b55ccb1133a3ba5ffddf09af4e920538e25e791191cdd68bc4e43be',
          'H3':'113f84b7cdec386aee1cf1cb5df7194757cfcd3371f4d45c68ee1c8dd01b9b91'}
inputs=['-420-s19','given420_-451-s19','given420_451-s19']
if hashlib.sha256(checker.read_bytes()).hexdigest()!='2e9386f0635b7cbf16d5395ffa2fcb10ff13a6d22305378274da3b78e733f849':
    raise ValueError('Use the archived drat-trim C checker build')
a.out.mkdir(parents=True,exist_ok=True)
with TemporaryDirectory(dir=a.out) as temporary:
    work=Path(temporary)
    env=dict(os.environ,W140_CERT=str(worker/'certificate'),W140_W93=str(w93),W140_OMA=str(oma),
             W140_OUT=str(work),W140_CHECKER=str(checker),PYTHONDONTWRITEBYTECODE='1')
    for i,name in enumerate(inputs,1):
        f=work/(name+'.lrat.gz');f.symlink_to((a.trace_dir/f.name).resolve())
        subprocess.run([sys.executable,str(scripts/'packet.py'),'420','451',str(i),str(f)],check=True,env=env)
    case=work/'packet-420-451'
    for h,digest in expected.items():
        file=next((case/'proofs').glob('*.'+h+'.lean'))
        if hashlib.sha256(file.read_bytes()).hexdigest()!=digest:raise ValueError(h+' source changed')
    subprocess.run([sys.executable,str(scripts/'check_packet.py')],check=True,env=env)
    for folder in ['reductions','proofs']:
        shutil.copytree(case/folder,a.out/folder,dirs_exist_ok=True)
    for f in case.glob('*.json'):shutil.copy2(f,a.out/f.name)
