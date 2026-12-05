"""Bind the W246 full proof to trusted checker, prerequisites and original Actions receipts."""
import argparse,hashlib
from pathlib import Path
from encoder import TARGET
root=Path(__file__).resolve().parent.parent
parser=argparse.ArgumentParser()
parser.add_argument('proof',type=Path);parser.add_argument('canonical')
parser.add_argument('output',type=Path)
args=parser.parse_args(); source=args.proof.read_bytes()
assert len(source)<=524288 and source
blob=hashlib.sha1(b'blob '+str(len(source)).encode()+b'\0'+source).hexdigest()
old=(root/'root-h1/final/ordered-worker.yml').read_text()
oldtarget='Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H1'
def typename(t):
    parent,last=t.rsplit('.',1)
    return 'OMA.R_'+parent.replace('.','_')+'.'+last
def change(old,before,after):
    assert before in old,before
    return old.replace(before,after)
for a,b in [
    (typename(oldtarget),typename(TARGET)),(oldtarget,TARGET),
    ('w126-h1-w93-ordered','w246-erdos107-h2'),('h1-w93-ordered','erdos107-h2'),
    ('erdos107-h1/w93-ordered','candidate'),('w126','w246'),('W126','W246'),
    ('5ca2da20c286d0f09e642c6d8fb11550d03ec1c3',args.canonical),
    ('3cb0499d26671f434619b7d4fb72907022031d3f',blob),
    ('Erdős 107 H1','Erdős 107 H2'),('Erdos107 H1:','Erdos107 H2:'),
    ('canonical=%s\\nmathlib=%s','canonical=%s\\nformal=%s\\nmathlib=%s')]:
    old=change(old,a,b)
guard='          sha256sum "canonical/$file" > result/proof.sha256'
old=change(old,guard,guard+'''
          parent="reductions/${TARGET%.*}.lean"
          test "$(git -C canonical rev-parse "HEAD:$parent")" = cd54fd00d3bd3436a560df5b6d2f69d7e9cbec06
          test "$(git -C canonical hash-object "$parent")" = cd54fd00d3bd3436a560df5b6d2f69d7e9cbec06''')
args.output.write_text(old)
