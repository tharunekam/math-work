"""Emit an H2 candidate restricting antecedent search to a conservative finite filter."""
from variable import *
from emit_signotope import array,balanced
def emit_table(flags, width, name='filterWord'):
    chunks=16
    records=[]
    for i in range(0,len(flags),chunks):
        cells=flags[i:i+chunks]
        z=sum(v<<(width*j) for j,v in enumerate(cells))
        assert all(((z>>(width*j))%(1<<width))==v for j,v in enumerate(cells))
        records.append(z)
    pages=[];code=''
    for i in range(0,len(records),64):
        row=name+str(i//64);code+=array(row,records[i:i+64]);pages.append((i,row))
    def join(a,b):return a[0],f'(if j < {b[0]} then {a[1]} else {b[1]})'
    page=balanced(pages,join)[1]
    return code+f'''def {name} (i : Nat) : Nat :=
  let j := i / {chunks}
  (({page}).getD (j % 64) 0 >>> ({width}*(i % {chunks}))) % {1<<width}
'''

def inject(src,vs,db,why,bound,kind,k,span,partition=None):
    occ,cnt=matrix(vs,db)
    if kind=='row':
        vals=[flags(h,k,span) for h in why]
        p=k*span
        factor=((1<<(p*((len(db)+p-1)//p)))-1)//((1<<p)-1)
        if span==1:
            method=f'def supportAllowed (i : Nat) := (filterWord (i-{bound}) * {hex(factor)}) &&& ((1 <<< i)-1)\n'
        else:
            method=f'''def spreadBuckets : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m => (if m%2 = 1 then {2**span-1} else 0) + (spreadBuckets n (m >>> 1) <<< {span})
def supportAllowed (i : Nat) := (spreadBuckets {k} (filterWord (i-{bound})) * {hex(factor)}) &&& ((1 <<< i)-1)
'''
    else:
        if partition is None:
            cols,masks=var_tables(db,occ,k,span)
            partition_code=''
            bucket_read=f'(l / {2*span}) % {k}'
        else:
            from cluster import tables
            assert len(partition)==len(vs) and max(partition)<k
            cols,masks=tables(db,occ,k,partition)
            partition_code=emit_table(partition,(k-1).bit_length(),'clusterVar')
            bucket_read='clusterVar (l / 2)'
        vals=[varflags(h,masks) for h in why]
        method=partition_code+f'''def bucketIncidences : Array Nat := Id.run do
  let occ := recoveryIndex.1
  let mut buckets := Array.replicate {k} 0
  for l in [:{2*len(vs)}] do
    let b := {bucket_read}
    buckets := buckets.modify b (fun w => w ||| occ.getD l 0)
  return buckets

def forbiddenBucketSets : Array Nat := Id.run do
  let cols := bucketIncidences
  let mut sets := #[]
  for g in [:{(k+3)//4}] do
    for mask in [:16] do
      let mut z := 0
      for j in [:4] do
        if mask.testBit j then z := z ||| cols.getD (4*g+j) 0
      sets := sets.push z
  return sets

def supportAllowed (i : Nat) : Nat := Id.run do
  let forbidden := {2**k-1} - filterWord (i-{bound})
  let sets := forbiddenBucketSets
  let mut z := 0
  for g in [:{(k+3)//4}] do
    z := z ||| sets.getD (g*16+(forbidden >>> (g*4)) % 16) 0
  return differenceBits ((1 <<< i)-1) z
'''
    lookup=emit_table(vals,k)
    head='def hints (i : Nat) : List Nat :='
    old='⟨((1 : Nat) <<< i) - 1, 0, matrix.2⟩'
    assert src.count(head)==1 and src.count(old)==1
    return src.replace(head,lookup+method+'\n'+head).replace(old,'⟨supportAllowed i, 0, matrix.2⟩')

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('source',type=Path);a.add_argument('output',type=Path)
    a.add_argument('kind',choices=('row','variable'));a.add_argument('buckets',type=int);a.add_argument('span',type=int)
    a.add_argument('--partition',type=Path)
    args=a.parse_args();data=read_proof(CNF,PROOF)
    code=inject(args.source.read_text(),*data,args.kind,args.buckets,args.span,json.loads(args.partition.read_text()) if args.partition else None)
    args.output.write_text(code)
    print(len(code.encode()),__import__('hashlib').sha256(code.encode()).hexdigest())
