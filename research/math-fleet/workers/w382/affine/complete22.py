"""Build and independently replay rational suffix certificates for all dense 22-point prefixes."""
import argparse
from collections import Counter
import gzip
import hashlib
import json
import math
import os
from pathlib import Path
import time
import numpy as np
from parity_duals import solve
from suffix_anchors import candidates, footprint, valid

DIGEST = "cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0"
SIZE = 265779

def inputs(path):
    raw=path.read_bytes()
    assert hashlib.sha256(raw).hexdigest()==DIGEST and len(raw)==8*SIZE
    words=np.frombuffer(raw,dtype='<u8')
    assert np.all(words[:-1]<words[1:])
    return words

def dump(path,data):
    path.write_text(json.dumps(data,indent=2)+'\n')

def mask_hits(words,anchor):
    return (words & np.uint64(anchor))==anchor

def make_block(words,stream,ordinal):
    covered=np.zeros(len(words),dtype=bool)
    stats=Counter()
    for i,word in enumerate(words):
        if covered[i]:continue
        m=int(word)
        assert m.bit_count()==22
        try:
            tree,number=solve(m,False,40,25000)
        except TimeoutError:
            stats['deferred']+=1
            continue
        anchors=[]
        for a in candidates(m,tree,18):
            hit=mask_hits(words,a)
            if np.any(hit & ~covered):
                anchors.append(a)
                covered|=hit
        assert covered[i] and anchors
        record=[ordinal,m,anchors,tree]
        stream.write((json.dumps(record,separators=(',',':'))+'\n').encode())
        stats['trees']+=1
        stats['anchors']+=len(anchors)
        stats['leaves']+=number['leaves']+number['conflicts']
        stats['nodes']+=number['nodes']
    return stats, [int(w) for w in words[~covered]]

def verify_file(path,words,first_block):
    covered=np.zeros(len(words),dtype=bool)
    counts=Counter()
    with gzip.open(path,'rt') as proof:
        for line in proof:
            block,m,anchors,tree=json.loads(line)
            start=(block-first_block)*512
            assert 0<=start<len(words)
            end=min(start+512,len(words))
            domain=words[start:end]
            assert m.bit_count()==22 and np.any(domain==m)
            conditions=footprint(tree,18)
            for a in anchors:
                assert a&m==a and valid(a,conditions)
                covered[start:end]|=mask_hits(domain,a)
            counts['trees']+=1
            counts['anchors']+=len(anchors)
            counts['geometric_leaves']+=len(conditions)
    return dict(counts),[int(w) for w in words[~covered]]

def lane(path,out,index,lanes):
    words=inputs(path)
    blocks=(len(words)+511)//512
    begin=blocks*index//lanes
    stop=blocks*(index+1)//lanes
    out.mkdir(parents=True,exist_ok=True)
    file=out/f'certificates-{index:03}.jsonl.gz'
    report=Counter()
    deferred=[]
    start_time=time.monotonic()
    with file.open('wb') as raw,gzip.GzipFile(fileobj=raw,mode='wb',mtime=0,filename='',compresslevel=4) as stream:
        for b in range(begin,stop):
            local,pending=make_block(words[512*b:512*(b+1)],stream,b)
            report.update(local);deferred.extend(pending)
            if (b-begin+1)%8==0:print('blocks',b+1-begin,'of',stop-begin,'trees',report['trees'],flush=True)
    word_begin=512*begin
    word_end=min(512*stop,len(words))
    checked,missing=verify_file(file,words[word_begin:word_end],begin)
    assert missing==deferred and checked['trees']==report['trees'] and checked['anchors']==report['anchors']
    receipt=dict(worker=os.getenv('GITHUB_SHA','local'),lane=index,lanes=lanes,
                 first=word_begin,stop=word_end,registered_goal=40,suffix_bound=18,
                 left_population=22,source_catalogue_sha256=DIGEST,domain=word_end-word_begin,
                 covered=word_end-word_begin-len(missing),uncovered=missing,generation=report,
                 independent=checked,seconds=time.monotonic()-start_time,bytes=file.stat().st_size,
                 sha256=hashlib.sha256(file.read_bytes()).hexdigest(),formal_replay='pending')
    dump(out/f'receipt-{index:03}.json',receipt)
    print('domain',receipt['domain'],'covered',receipt['covered'],'seconds',round(receipt['seconds'],2),flush=True)
    assert not missing, f'{len(missing)} masks still require a certificate'

def calibrate(path,out):
    import io
    words=inputs(path)
    # A sorted uniform sample measures solver cost across the full catalogue.
    sample=words[np.linspace(0,len(words)-1,192,dtype=int)]
    start=time.monotonic()
    result,missing=make_block(sample,io.BytesIO(),0)
    elapsed=time.monotonic()-start
    assert not missing
    estimate=elapsed/len(sample)*len(words)*1.35
    slim_lanes=max(4,math.ceil(estimate/425))
    if slim_lanes<=32:
        count=slim_lanes;runner='ubuntu-slim';minutes=15
    else:
        count=max(8,min(24,math.ceil(estimate/2400)));runner='ubuntu-24.04';minutes=150
    plan=dict(worker=os.getenv('GITHUB_SHA','local'),source_catalogue_sha256=DIGEST,
              sample_entries=len(sample),sample_seconds=elapsed,sample_stats=result,
              estimated_total_seconds=estimate,lanes=count,runner=runner,timeout=minutes)
    dump(out,plan)
    print(json.dumps(plan),flush=True)
    if 'GITHUB_OUTPUT' in os.environ:
        with open(os.environ['GITHUB_OUTPUT'],'a') as f:
            print('matrix='+json.dumps({'lane':list(range(count))},separators=(',',':')),file=f)
            print('runner='+runner,file=f);print('minutes='+str(minutes),file=f);print('lanes='+str(count),file=f)

def join(folder,plan,catalogue):
    words=inputs(catalogue)
    p=json.loads(plan.read_bytes())
    receipts=[json.loads((folder/f'receipt-{i:03}.json').read_bytes()) for i in range(p['lanes'])]
    previous=0
    for i,r in enumerate(receipts):
        assert r['worker']==p['worker'] and r['source_catalogue_sha256']==DIGEST
        assert r['lane']==i and r['lanes']==p['lanes'] and r['first']==previous
        assert r['covered']==r['domain']==r['stop']-r['first'] and not r['uncovered']
        proof=folder/f'certificates-{i:03}.jsonl.gz'
        assert proof.stat().st_size==r['bytes'] and hashlib.sha256(proof.read_bytes()).hexdigest()==r['sha256']
        checked,missing=verify_file(proof,words[r['first']:r['stop']],r['first']//512)
        assert checked==r['independent'] and not missing
        previous=r['stop']
    assert previous==SIZE
    result=dict(worker=p['worker'],prefix_population=22,suffix_bound=18,covered=SIZE,
                source_catalogue_sha256=DIGEST,native_certificates=sum(r['generation']['trees'] for r in receipts),
                anchors=sum(r['generation']['anchors'] for r in receipts),
                leaves=sum(r['independent']['geometric_leaves'] for r in receipts),lanes=receipts,formal_replay='pending')
    dump(folder/'all-22-result.json',result)
    print(result['covered'],result['native_certificates'],result['anchors'],result['leaves'])

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=['calibrate','lane','join'])
    parser.add_argument('first',type=Path);parser.add_argument('second',type=Path)
    parser.add_argument('--index',type=int,default=0);parser.add_argument('--lanes',type=int,default=1)
    parser.add_argument('--catalogue',type=Path)
    args=parser.parse_args()
    if args.mode=='calibrate':calibrate(args.first,args.second)
    elif args.mode=='lane':lane(args.first,args.second,args.index,args.lanes)
    else:
        if args.catalogue is None:parser.error("join requires --catalogue")
        join(args.first,args.second,args.catalogue)
