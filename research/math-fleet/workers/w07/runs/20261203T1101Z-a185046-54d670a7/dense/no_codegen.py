"""Mark transparent data definitions noncomputable without changing their types or bodies."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import re

pattern=re.compile(rb'^(?P<visibility>(?:private |protected )?)def (?P<name>[^\s:(]+)',re.M)
def transform(src,dst):
    before=src.read_bytes()
    edits=[]
    def mark(m):
        position=m.start()+len(m['visibility'])
        edits.append({'original_byte':position,'name':m['name'].decode()})
        return m['visibility']+b'noncomputable def '+m['name']
    after=pattern.sub(mark,before)
    reverse=after
    for index,item in reversed(list(enumerate(edits))):
        pos=item['original_byte']+index*len(b'noncomputable ')
        assert reverse[pos:pos+14]==b'noncomputable '
        reverse=reverse[:pos]+reverse[pos+14:]
    assert reverse==before
    dst.parent.mkdir(parents=True,exist_ok=True);dst.write_bytes(after)
    return dict(input=src.name,output=dst.name,before_sha256=sha256(before).hexdigest(),
                after_sha256=sha256(after).hexdigest(),bytes_before=len(before),bytes_after=len(after),
                exact_reconstruction=True,definitions=edits)

if __name__=='__main__':
    here=Path(__file__).resolve().parent
    cli=argparse.ArgumentParser();cli.add_argument('source',nargs='?',type=Path);cli.add_argument('target',nargs='?',type=Path)
    args=cli.parse_args()
    if args.source:
        assert args.target
        print(json.dumps(transform(args.source,args.target),indent=2));raise SystemExit
    base=here/'alternate-701';out=base/'no-codegen'
    files=[(base/'DenseData.part','DenseData.part'),(here/'DenseCore.part','DenseCore.part'),
           (base/'SieveSound.part','SieveSound.part'),(base/'DenseFactsFast.part','DenseFactsFast.part'),
           (base/'DenseFactsBounded.part','DenseFactsBounded.part'),(base/'DenseBlocks.part','DenseBlocks.part')]
    receipts=[transform(src,out/name) for src,name in files]
    (out/'audit.json').write_text(json.dumps(receipts,indent=2)+'\n')
    print(json.dumps({r['input']:len(r['definitions']) for r in receipts}))
