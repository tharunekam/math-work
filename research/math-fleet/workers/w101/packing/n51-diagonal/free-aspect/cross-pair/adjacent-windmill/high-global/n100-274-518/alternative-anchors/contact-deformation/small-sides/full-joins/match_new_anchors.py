"""Join actual square geometries to raw prefix complements by disjoint oblong replacements."""
from collections import Counter,defaultdict
import argparse, gzip, hashlib, json, os
from pathlib import Path

root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument('target',type=int)
parser.add_argument('first',type=int)
parser.add_argument('end',type=int)
parser.add_argument('--catalogue',choices=['all','initial748'],default='all')
parser.add_argument('--owners',type=int,nargs=2,default=[0,1000000])
parser.add_argument('--direct', nargs='*',default=[])
args=parser.parse_args()
side=args.target
def read(path):return json.loads(path.read_bytes())
if args.catalogue=='initial748':
    assert side==518
    pre=read(root/'support.json')
    pool=[(k,int(word,16)) for k,word,*_ in pre['rows']]
    owners=[]
    for i,first,raw in pre['anchors']:
        r=int(raw,16)
        owners.append([274,518,first,raw,[j for j,(k,w) in enumerate(pool) if (w&r)==w]])
else:
    # Original side-ordered anchor blocks avoid loading a 14008-owner table for
    # a small shard. Global owner ordinals agree with the frozen all-side index.
    starts={574:(0,3821),562:(3821,14008),530:(17829,11109),518:(28938,1672)}
    index_file=os.environ.get('W101_OWNER_INDEX')
    if index_file:
        block0=json.loads(gzip.decompress(Path(index_file).read_bytes()))
        starts={int(k):v for k,v in block0['summary']['sideRanges'].items()}
    global_start,owner_total=starts[side]
    a,n=args.owners
    stop=min(owner_total,a+n)
    newpool={};owners=[];closures={}
    for global_ord in range(global_start+a,global_start+stop):
        block_start=global_ord//1200*1200
        if global_ord==global_start+a or global_ord==block_start:
            block=Path(os.environ.get('W101_SUPPORT_BLOCKS',root/'exact-side-blocks'))/f'raw-{block_start:05d}.json.gz'
            if not block.exists():raise SystemExit('awaiting '+block.name)
            block=json.loads(gzip.decompress(block.read_bytes()))
            closures[block_start]=[block['summary']['recipeCount'],block['summary'].get('directAdditions',{}),len(block['summary']['above512'])]
            if block['summary']['above512']:
                # Any original cap is preserved with owner and effective kind.
                print('bounded leaf-set source',block_start,block['summary']['above512'],flush=True)
        s,t,first,raw,indices=block['owners'][global_ord-block_start]
        assert t==side
        ds=[]
        for j in indices:
            k,v=block['pool'][j]
            ds.append(newpool.setdefault((k,v),len(newpool)))
        owners.append([s,t,first,raw,ds])
    pool=[(k,int(v,16)) for k,v in newpool]
    del newpool,block
owner_offset,owner_limit=args.owners
if args.catalogue=='initial748':
    owner_total=len(owners);owners=owners[owner_offset:owner_offset+owner_limit]
new_rules=[];new_rule_files={}
for path in args.direct:
    src=Path(path)
    if not src.is_absolute():src=root/src
    doc=read(src)
    new_rule_files[src.name]=hashlib.sha256(src.read_bytes()).hexdigest()
    new_rules.extend((k,int(m,16)) for k,m,*_ in doc['rows'])
new_rules=list(set(new_rules));extra_edges=0
# A 101-bit raw set is small enough for one native Python integer.
def bits(word):
    while word:
        b=word&-word
        yield b.bit_length()
        word^=b
def area(word):
    return sum(k*(k+1) for k in bits(word))
# Maximum disjoint uses of an effective kind k is bounded both by the number
# of different physical leaf sets and by the available raw area of their union.
available=defaultdict(int);raw_masks=[];inventory=[]
for i,(_,_,first,raw,ids) in enumerate(owners):
    raw=int(raw,16);raw_masks.append(raw)
    by=defaultdict(list)
    for k in bits(raw):by[k].append(1<<(k-1))
    for j in ids:
        k,w=pool[j]
        assert w&raw==w
        by[k].append(w)
    for k,w in new_rules:
        if (w&raw)==w and w not in by[k]:
            by[k].append(w);extra_edges+=1
    structure={}
    for k,leaf in by.items():
        union=0;common=raw
        for w in leaf:union|=w;common&=w
        # One available use unless two physically disjoint supports can occur.
        upper=1 if common else min(len(leaf),area(union)//(k*(k+1)))
        for m in range(1,min(upper,8)+1):available[k,m]|=1<<i
        structure[k]=(union,common,leaf)
    inventory.append(structure)
del pool
def cover(choices,raw,limit=2000000):
    # Column bit vectors store candidate indices. Choosing a row removes every
    # intersecting row in bulk without replicating a Python tuple per leaf.
    size=sum(map(len,choices))
    if not size:return (None,1,False)
    octets=(size+7)//8
    width=100+len(choices)
    columns=[bytearray(octets) for _ in range(width)]
    entries=[]
    for slot,opts in enumerate(choices):
        tag=1<<(100+slot)
        for word in opts:
            assert word&raw==word
            index=len(entries); mask=tag|word
            octet=index//8;byte=1<<(index%8)
            for bit in bits(mask):columns[bit-1][octet]|=byte
            entries.append((mask,slot,word))
    cols=[int.from_bytes(c,'little') for c in columns]
    target=raw|(((1<<len(choices))-1)<<100)
    nodes=0;capped=False;trail=[];memo={}
    def visit(left,active):
        nonlocal nodes,capped
        if not left:return list(trail)
        nodes+=1
        if nodes>limit:capped=True;return None
        few=None;score=10**12
        for col in bits(left):
            items=cols[col-1]&active
            if not items:return None
            n=items.bit_count()
            if n<score:score=n;few=items
        for rownum in bits(few):
            idx=rownum-1;mask,slot,word=entries[idx]
            banned=memo.get(idx)
            if banned is None:
                banned=0
                for b in bits(mask):banned|=cols[b-1]
                if len(memo)<256:memo[idx]=banned
            trail.append([slot,format(word,'x')])
            answer=visit(left^mask,active&~banned)
            if answer is not None:return answer
            trail.pop()
            if capped:break
        return None
    result=visit(target,(1<<size)-1)
    return result,nodes,capped
seen=set();gated=union_count=forced_reject=nodes=0;witnesses=[];holes=[]
idx=root/'orientation-results'/f'frame-index-{side}-{args.first:04d}-{args.end:04d}.json.gz'
records=json.loads(gzip.decompress(idx.read_bytes()))
near_one=0;min_deficit=100;near_examples=[]
def triage(counts,need):
    poolmask=(1<<len(owners))-1
    # c0 and c1 are the owners supporting every demanded multiplicity, or
    # all except at most one panel, respectively. A repeated kind costs just
    # one missing panel only if the remaining demand for that kind is met.
    c0=c1=poolmask
    for k,num in counts:
        enough=available.get((k,min(8,num)),0)
        less=available.get((k,min(8,num-1)),0) if num>1 else poolmask
        c1=(c1&enough)|(c0&less)
        c0&=enough
        if not c1:break
    return c0,c1&~c0
for labels,filename,row,rep in records:
    ids=tuple(labels);assert len(ids)>=1
    key=tuple(sorted(Counter(ids).items()));m,close=triage(key,len(ids))
    near_one+=close.bit_count()
    if close and len(near_examples)<12:
        own=(close&-close).bit_length()-1
        shortage=[k for k,num in key if not ((available.get((k,min(8,num)),0)>>own)&1)]
        near_examples.append([filename,row,rep,owners[own][2],shortage])
    for bit in bits(m):
        owner=bit-1;data=inventory[owner];r=raw_masks[owner];gated+=1
        possible=0;required=0;failure=False
        for k,demand in key:
            union,common,_=data[k];possible|=union
            if common&required or (common and demand>1):failure=True;break
            required|=common
        if failure:forced_reject+=1;continue
        if possible!=r:continue
        union_count+=1
        choice=[data[k][2] for k in labels]
        assign,n,cutoff=cover(choice,r)
        nodes+=n
        if cutoff:holes.append([filename,row,owner+owner_offset,n])
        if assign is not None:
            cert={'owner':owners[owner][:4],'file':filename,'row':row,'representative':rep,'sortedLabels':labels,'leaves':assign}
            witnesses.append(cert);print('PHYSICAL EXPANSION',json.dumps(cert,separators=(',',':')),flush=True)
raw=gzip.decompress(idx.read_bytes())
out={'closureBlocks':closures if args.catalogue=='all' else {},'side':side,'catalogue':args.catalogue,'sourceRange':[args.first,args.end],'ownerOffset':owner_offset,'totalOwners':owner_total,'anchors':len(owners),'indexSha256':hashlib.sha256(raw).hexdigest(),'directRawRules':new_rule_files,'extraOwnerApplications':extra_edges,'distinctPanelMultisets':len(records),'availableMultisetPairs':gated,'onePanelShortOfMultiplicity':near_one,'examples':near_examples,'forcedCollision':forced_reject,'allRawCoveredPairs':union_count,'searchNodes':nodes,'capped':holes,'witnesses':witnesses}
name=os.environ.get('W101_SEARCH_NAME','')+('augmented-' if args.direct else '')+f'join-{side}-{args.catalogue}-{args.first:04}-{args.end:04}-owners{owner_offset:05}.json'
(root/'orientation-results'/name).write_text(json.dumps(out,separators=(',',':'))+'\n')
print('RESULT',json.dumps({k:v if k not in ['examples','capped','witnesses'] else len(v) for k,v in out.items()}),flush=True)
