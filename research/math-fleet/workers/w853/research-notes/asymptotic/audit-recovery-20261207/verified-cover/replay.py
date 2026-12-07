from pathlib import Path
import sys,subprocess,tempfile,shutil
here=Path(__file__).resolve().parent;base=Path(sys.argv[1]).resolve();n=int(sys.argv[2]);assert n in (61,65,67)
names=[f'cutoff-{n}-medium.js',f'conditional-{n}-plan.json','conditional-continuous-energy.js']
with tempfile.TemporaryDirectory() as temp:
    root=Path(temp)
    for p in base.iterdir():
        if p.is_file() and p.name not in names:(root/p.name).symlink_to(p)
    for name in names:shutil.copyfile(here/name,root/name)
    js=f"const r=require('./cutoff-{n}.json');console.log(JSON.stringify(require('./cutoff-{n}-medium').verify(r.prices,r.moments,r.table)));"
    subprocess.run(['node','--max-old-space-size=212','-e',js],cwd=root,check=True)
