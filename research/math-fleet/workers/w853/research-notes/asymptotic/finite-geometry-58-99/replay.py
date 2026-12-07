"""Replay original consumer entrypoints in a temporary sparse overlay with the geometric repair."""
import argparse, hashlib, json, os, shutil, subprocess, tempfile
from pathlib import Path

parser=argparse.ArgumentParser()
parser.add_argument('asymptotic',type=Path)
parser.add_argument('orders',nargs='*',type=int,default=[61,64,65,67,70,80,90])
parser.add_argument('--receipts',type=Path)
args=parser.parse_args()
root=args.asymptotic.resolve()
here=Path(__file__).resolve().parent
if args.receipts: args.receipts.mkdir(parents=True,exist_ok=True)
for n in args.orders:
    if n not in (58,61,64,65,67,70,80,90): parser.error('unknown primary index')
with tempfile.TemporaryDirectory() as temp:
    proj=Path(temp)
    out=proj/'research-notes'/'asymptotic'
    # Copy only the finite package. Keep mutable temporary builds separate from inputs.
    shutil.copytree(root,out)
    os.symlink(root.parent.parent/'arithmetic',proj/'arithmetic')
    for name in ('interpolation-shape.js','finite-shape-sites.js'):
        shutil.copyfile(here/name,out/name)
    for n in args.orders:
        stem='cutoff-58-60' if n==58 else f'cutoff-{n}'
        command=['node','--max-old-space-size=320',stem+'.js']
        if n!=58: command.append('natural-profile/profile.json')
        result=subprocess.run(command,cwd=out,stdout=subprocess.PIPE,check=True)
        expected=(root/(stem+'.json')).read_bytes()
        got=result.stdout
        # Some historic exporters omit the final line break.
        same=json.loads(expected)==json.loads(got)
        record={'orderPacket':n,'command':command,'sha256':hashlib.sha256(got).hexdigest(),'bytes':len(got),
                'archiveSHA256':hashlib.sha256(expected).hexdigest(),'parsedEqual':same}
        print(json.dumps(record,sort_keys=True),flush=True)
        if args.receipts: (args.receipts/f'{stem}.json').write_bytes(got)
        if not same: raise SystemExit(f'primary result differs at {n}, inspect both records')
