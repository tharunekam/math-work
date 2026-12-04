"""Recheck arithmetic receipts or regenerate one or all segments with byte-for-byte log comparison."""
from pathlib import Path
import argparse,json,subprocess,tempfile
root=Path(__file__).resolve().parent
p=argparse.ArgumentParser()
p.add_argument('--full',choices=['A','B','C','D','all'])
args=p.parse_args()
subprocess.run(['python3',root/'audit_segment_receipts.py',root,'--primary'],check=True)
subprocess.run(['python3',root/'audit_bulk_witness.py',*('fixture-'+s for s in ['stride','threshold','covered','three1','three2'])],cwd=root,check=True)
if args.full:
    parts=json.loads((root/'common-final-audit.json').read_text())['segments']
    with tempfile.TemporaryDirectory() as tmp:
        for name in ['bulk_ap','bulk_witness']:
            cmd=['g++','-std=c++20','-O3','-march=native',str(root/(name+'.cpp'))]
            if name=='bulk_witness':cmd+=['-lcrypto']
            subprocess.run([*cmd,'-o',str(Path(tmp)/name)],check=True)
        for row in parts:
            tag=row['segment']
            if args.full!='all' and tag!=args.full:continue
            av=[str(row['lo']),str(row['hi']),'577507','1742262','4000000','60','3']
            for name,kind,tail in [('bulk_ap','family',[]),('bulk_witness','digest',['-'])]:
                out=subprocess.run([Path(tmp)/name,*av,*tail],capture_output=True,check=True)
                assert out.stdout==(root/('common-'+kind+'-'+tag+'.jsonl')).read_bytes()
                assert out.stderr==(root/('common-'+kind+'-'+tag+'.log')).read_bytes()
