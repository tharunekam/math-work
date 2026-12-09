"""Preserve each eleven-line extension as its added mask and its exact original permutation."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import struct

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('action',choices=('pack','check'))
for name in ('previous','packed','identity'):parser.add_argument(name,type=Path)
parser.add_argument('--parents',type=Path)
args=parser.parse_args()
expected=json.loads(args.identity.read_bytes())
assert expected['summary']['rank']==11
def rank_order(base,order):
    remaining=list(base)
    index=0
    for row in order:
        digit=remaining.index(row)
        index=index*len(remaining)+digit
        remaining.pop(digit)
    assert not remaining
    return index
def decode_order(base,index):
    digits=[]
    for size in range(1,len(base)+1):
        index,digit=divmod(index,size)
        digits.append(digit)
    assert index==0
    remaining=list(base)
    return [remaining.pop(d) for d in reversed(digits)]

header=b'E19-R11-edges-v1\n'
count=0
edges=0
previous_hash=sha256()
parent_hash=sha256()
if args.action=='pack':
    assert args.parents
    with args.previous.open('rb') as preceding,args.parents.open('rb') as parents, \
            args.packed.open('wb') as stream,gzip.GzipFile(fileobj=stream,filename='',mode='wb',mtime=0,compresslevel=5) as output:
        output.write(header)
        for text in preceding:
            previous_hash.update(text)
            line=next(parents)
            parent_hash.update(line)
            parent,witnesses=json.loads(line)
            assert parent==json.loads(text)
            output.write(struct.pack('<H',len(witnesses)))
            encoded=bytearray()
            for mask,order in witnesses:
                assert 0<=mask<4096 and mask not in parent and len(order)==11
                code=(rank_order([mask,*parent],order)<<12)|mask
                encoded.extend(code.to_bytes(5,'little'))
            output.write(encoded)
            count+=1
            edges+=len(witnesses)
        assert not parents.read(1)
else:
    with args.previous.open('rb') as preceding,gzip.open(args.packed,'rb') as stream:
        assert stream.read(len(header))==header
        for text in preceding:
            previous_hash.update(text)
            parent=json.loads(text)
            length=struct.unpack('<H',stream.read(2))[0]
            witnesses=[]
            for _ in range(length):
                raw=stream.read(5)
                assert len(raw)==5
                code=int.from_bytes(raw,'little')
                mask=code&4095
                assert mask not in parent
                witnesses.append([mask,decode_order([mask,*parent],code>>12)])
            line=(json.dumps([parent,witnesses],separators=(',',':'))+'\n').encode()
            parent_hash.update(line)
            count+=1
            edges+=length
        assert not stream.read(1)
assert (count,edges)==(expected['summary']['parents'],expected['summary']['edges'])
assert previous_hash.hexdigest()==expected['provenance']['previous']
assert parent_hash.hexdigest()==expected['files']['parents.ndjson']['sha256']
print(args.action,count,edges,parent_hash.hexdigest())
