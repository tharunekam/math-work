"""Bind exactly one clean submission commit to one immutable replay request."""
import argparse,hashlib,json,re,subprocess
from pathlib import Path
from run_stock import FILES
p=argparse.ArgumentParser(description=__doc__);p.add_argument('checkout',type=Path);p.add_argument('output',type=Path);p.add_argument('--canonical-base',required=True,help='the independently fetched upstream/main commit')
a=p.parse_args()
def git(*args):return subprocess.check_output(['git','-C',str(a.checkout),*args])
head=git('rev-parse','HEAD').decode().strip()
base=git('rev-parse','HEAD^').decode().strip()
assert re.fullmatch('[0-9a-f]{40}',head) and base==a.canonical_base
assert {tuple(x.split('\t')) for x in git('diff','--name-status',base,head).decode().splitlines()}=={('A',p) for p in FILES}
a.output.write_text(json.dumps(dict(head=head,base=base,sha256={p:hashlib.sha256(git('show','HEAD:'+p)).hexdigest() for p in FILES}),indent=2)+'\n')
