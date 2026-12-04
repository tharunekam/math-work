"""Source-only replay; outputs are checked against the immutable input files."""
import argparse,json,shutil,subprocess,sys,tempfile
from pathlib import Path
parser=argparse.ArgumentParser();parser.add_argument('--gp',default='gp');args=parser.parse_args()
here=Path(__file__).resolve().parent
general=here.parent.parent/'general'
prime=general/'ratio2/twist4-certificate'
model=[general/'ratio2'/f for f in ['classes.gp','pair.gp','shared45.gp','outer_fields.gp','matching-descent/global.gp']]
def gp(wd,paths):
    z=subprocess.run([args.gp,'-fq','-s','750M',*map(str,paths)],cwd=wd,capture_output=True,text=True,check=True)
    if z.stderr:raise ValueError(z.stderr)
    return z.stdout.splitlines()
def compare(rows,filename):
    if rows!=(here/filename).read_text().splitlines():raise ValueError(filename)
with tempfile.TemporaryDirectory() as tempdir:
    wd=Path(tempdir);shutil.copy(prime/'even.gp',wd/'even.gp')
    src=json.loads((prime/'receipt.json').read_text())
    cells=[x[:3] for x in src['dyadic_disks']]
    (wd/'bad2_cells.gp').write_text('disks2J='+str(cells)+';\n')
    compare(gp(wd,[here/'independent_log.gp']),'log_receipt.txt')
    output=gp(wd,[model[0],here/'rank_check.gp',*model[1:],here/'native_edges.gp',here/'residue_export.gp'])
    for prefixes,file in [ (('RANK ',),'rank_receipt.txt'),(('INDEPENDENT EDGE ','KNOWN EDGE '),'edge_receipt.txt'),(('RESIDUE DATA ',),'residue_fields.txt')]:
        compare([s for s in output if s.startswith(prefixes)],file)
subprocess.run([sys.executable,str(here/'verify.py')],check=True)
