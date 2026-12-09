"""Generate a binary catalogue and compositional certificates from original W632 row orders."""
from argparse import ArgumentParser
from pathlib import Path
import json


def natlist(model):
    return '['+','.join(map(str,model))+']'


def reconstruct(order):
    support = 0
    for mask in order:
        support |= mask
    keys = sorted(sum(((mask >> v) & 1) << i for i,mask in enumerate(order))
                  for v in range(support.bit_length()))
    return tuple(sum(((key >> i) & 1) << j for j,key in enumerate(keys))
                 for i in range(len(order)))


def split(lo,hi):
    return lo+(hi-lo)//2


def expression(lo,hi,leaf,branch,cut,key):
    if cut and hi-lo<=cut:
        return key(lo,hi)
    if hi-lo==1:
        return leaf(lo)
    mid=split(lo,hi)
    return branch(expression(lo,mid,leaf,branch,cut,key),
                  expression(mid,hi,leaf,branch,cut,key))


def segments(lo,hi,limit):
    if hi-lo<=limit:
        yield lo,hi
    else:
        mid=split(lo,hi)
        yield from segments(lo,mid,limit)
        yield from segments(mid,hi,limit)


def codebook(models):
    addresses={}
    def visit(lo,hi,offset,bit):
        if hi-lo==1:
            key=tuple(models[lo])
            assert key not in addresses
            addresses[key]=offset
        else:
            mid=split(lo,hi)
            visit(lo,mid,offset,2*bit)
            visit(mid,hi,offset+bit,2*bit)
    visit(0,len(models),0,1)
    return addresses


def write(out, name, imports, namespace, lines):
    (out/(name+'.lean')).write_text('\n'.join([
        *('import '+t for t in imports),'','namespace '+namespace,
        'open E19IndexedCensus','set_option maxRecDepth 120000',
        'set_option maxHeartbeats 0',*lines,'end '+namespace,'']))


def bank(out,depth,models,chunk,definitions_per_module):
    prefix=f'E19IndexedRank{depth}'
    group=lambda lo,hi:f'bank{lo}to{hi}'
    ranges=list(segments(0,len(models),chunk))
    def tree(lo,hi,cut):
        return expression(lo,hi,lambda i:'(.leaf '+natlist(models[i])+')',
                          lambda l,r:'(.branch '+l+' '+r+')',cut,group)
    modules=[]
    owners={}
    for start in range(0,len(ranges),definitions_per_module):
        block=ranges[start:start+definitions_per_module]
        name=prefix+'Bank'+str(block[0][0])
        definitions=[]
        for lo,hi in block:
            owners[lo]=name
            definitions.append('def '+group(lo,hi)+' : Bank := '+tree(lo,hi,0))
        write(out,name,['E19IndexedCensus'],prefix,definitions)
        modules.append(name)
    name=prefix+'Bank'
    write(out,name,modules,prefix,['def bank : Bank := '+tree(0,len(models),chunk)])
    return modules+[name],owners


def generate(out,depth,data,chunk,definitions_per_module=32):
    parents=data['parents']
    old=[p for p,es in parents]
    next_models=data['models']
    prefix=f'E19IndexedRank{depth}'
    previous=f'E19IndexedRank{depth-1}'
    left,left_owner=bank(out,depth-1,old,chunk,definitions_per_module)
    right,_=bank(out,depth,next_models,chunk,definitions_per_module)
    addresses=codebook(next_models)
    pages=[]
    all_audits={}
    pg=lambda lo,hi:f'page{lo}to{hi}'
    for lo,hi in segments(0,len(old),chunk):
        name=prefix+'Page'+str(lo)
        lines=[]
        for i in range(lo,hi):
            p,edges=parents[i]
            witness=[]
            for mask,order in edges:
                assert sorted(order)==sorted([mask,*p])
                addr=addresses[reconstruct(order)]
                witness.append(f'⟨⟨{mask},{natlist(order)}⟩,{addr}⟩')
            lines += [f'private def edges{i} : List IndexedEdge := ['+',\n'.join(witness)+']',
                f'private theorem leaf{i} : Transition (.leaf {natlist(p)}) bank :=',
                f'  leaf_entry _ _ edges{i} (by decide +kernel) (by decide +kernel)']
        term=expression(lo,hi,lambda i:'leaf'+str(i),lambda l,r:'(branch_entries '+l+' '+r+')',0,None)
        th=pg(lo,hi)
        lines += [f'theorem {th} : Transition ({previous}.bank{lo}to{hi}) bank :=', '  '+term, '#print axioms '+th]
        write(out,name,[left_owner[lo],right[-1]],prefix,lines)
        pages.append(name);all_audits[name]=prefix+'.'+th
    term=expression(0,len(old),None,lambda l,r:'(branch_entries '+l+' '+r+')',chunk,pg)
    result=prefix+'Transition'
    write(out,result,[left[-1],*pages],prefix,[
        f'theorem transition : Transition {previous}.bank bank :=','  '+term,'#print axioms transition'])
    all_audits[result]=prefix+'.transition'
    if depth >= 2:
        link = prefix + 'Coverage'
        prev_flat = f'E19CensusDepth{depth-1}'
        previous_proof = f'E19CensusFirst{depth-1}'
        write(out, link, [result,previous_proof], prefix, [
            f'theorem previous_order : {previous}.bank.rows = {prev_flat}.models := rfl',
            'theorem covers {m : Nat} {rows : List Nat}',
            '    (legal : E19CensusInduction.Legal (m :: rows))',
            f'    (nd : (m :: rows).Nodup) (size : rows.length = {depth-1}) :',
            '    ∃ p ∈ bank.rows, E19Unordered.Equivalent 12 (m :: rows) p := by',
            '  have prev : E19CensusInduction.Legal rows := by',
            '    cases legal with | extend previous _ _ _ _ _ => exact previous',
            '  have oldND := (List.nodup_cons.mp nd).2',
            f'  obtain ⟨p,hp,iso⟩ := {previous_proof}.covers prev oldND (Nat.le_of_eq size)',
            '  rw [size] at hp',
            f'  change p ∈ {prev_flat}.models at hp',
            '  rw [← previous_order] at hp',
            '  exact extend_family ⟨p,hp,iso⟩ transition legal oldND',
            '#print axioms previous_order', '#print axioms covers'])
    order=[*left,*right,*pages,result]
    return {'rank':depth,'parents':len(old),'models':len(next_models),
        'edges':sum(len(es) for _,es in parents),'modules':order,'audits':all_audits}


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('rows',type=Path)
    parser.add_argument('out',type=Path)
    parser.add_argument('rank',type=int)
    parser.add_argument('--chunk',type=int,default=12)
    parser.add_argument('--definitions-per-module',type=int,default=32)
    args=parser.parse_args()
    if min(args.chunk,args.rank,args.definitions_per_module)<1:
        parser.error('rank, chunk size and definitions per module must be positive')
    args.out.mkdir(exist_ok=True,parents=True)
    data=json.loads(args.rows.read_bytes())
    result=generate(args.out,args.rank,data,args.chunk,args.definitions_per_module)
    (args.out/f'indexed-rank-{args.rank}.json').write_text(json.dumps(result,indent=2)+'\n')
    print({k:v for k,v in result.items() if k not in ['modules','audits']},len(result['modules']),'modules')
