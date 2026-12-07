"""Prove coverage of every finite graph through order seven using frozen explicit permutations."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
from nine_catalogue_batches import parent_source
from seven_catalogue import check


def write(output,name,imports,body,prints):
    source='\n'.join(['module','prelude',*('public import W868Draft.'+x for x in imports),'',
        'set_option maxRecDepth 65536','', '@[expose] public section','',body,'',
        *('#print axioms '+x for x in prints),''])
    p=output/(name+'.lean');p.write_text(source)
    return {'module':'W868Draft.'+name,'source':str(p.resolve()),
            'sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'bytes':p.stat().st_size}


def generate(certificate,output,batch_size):
    check(certificate)
    levels=certificate['levels'];output.mkdir(exist_ok=True,parents=True)
    sources=[]
    for order in range(1,8):
        n=order-1;parents=levels[n];targets=levels[order];width=1<<n;blocks=[]
        for start in range(0,len(parents),batch_size):
            stop=min(start+batch_size,len(parents));count=stop-start
            name=f'AllCatalogueStage{order}Batch{start}';namespace=f'W868.NineCatalogue.AllStage{order}Batch{start}'
            body=[f'namespace {namespace}','','open W868.SevenFamily','',
                'def ExtensionOutcome (old m : Nat) : Prop :=',
                f'  ∃ i, Represents (bits (W868.SevenFamily.table{order} i)) (extension {n} old m)','']
            for k in range(start,stop):
                raw=[2|(sum(v<<(4*i) for i,v in enumerate(p))<<2)
                     for _,p in certificate['transitions'][n][k]]
                part,_=parent_source(order,k,parents[k],raw,targets,'full',
                    f'W868.SevenFamily.table{order}',all_graphs=True)
                body.append(part)
            body += [f'def parentIndex (j : Fin {count}) : Fin {len(parents)} :=',
                f'  ⟨({start}+j.val)%{len(parents)},Nat.mod_lt _ (by decide)⟩','',
                f'theorem complete (j : Fin {count}) (m : Fin {width}) :',
                f'    ExtensionOutcome (W868.SevenFamily.table{n} (parentIndex j)) m.val := by',
                '  rcases j with ⟨j,bound⟩','  match j with']
            for off,k in enumerate(range(start,stop)):
                body += [f'  | {off} =>',
                    f'    have source : W868.SevenFamily.table{n} (parentIndex (⟨{off},by decide⟩ : Fin {count})) = {parents[k]} := by decide',
                    '    rw [source]',f'    exact Parent{k}.complete m']
            body += [f'  | j+{count} => omega','',f'end {namespace}']
            sources.append(write(output,name,['SevenCatalogueData','NineCatalogueBoolean'],'\n'.join(body),[namespace+'.complete']))
            blocks.append((name,namespace,start,count))
        name=f'AllCatalogueCoverage{order}'
        body=['namespace W868.NineCatalogue','','open W868.SevenFamily','',
            f'theorem allSteps{order} (k : Fin {len(parents)}) (m : Fin (2^{n})) :',
            f'    ∃ i, Represents (bits (W868.SevenFamily.table{order} i))',
            f'      (extension {n} (W868.SevenFamily.table{n} k) m.val) := by']
        for index,(_,ns,start,count) in enumerate(blocks):
            final=index==len(blocks)-1;indent='  ' if final else '    '
            if not final:
                body += [f'  by_cases before{start} : k.val < {start+count}',
                    f'  · let j : Fin {count} := ⟨k.val-{start},by omega⟩']
            else:body += [f'  let j : Fin {count} := ⟨k.val-{start},by omega⟩']
            body += [indent+f'have equal : {ns}.parentIndex j = k := by',indent+'  apply Fin.ext',
                indent+f'  change ({start}+(k.val-{start}))%{len(parents)}=k.val',indent+'  omega',
                indent+f'simpa only [{ns}.ExtensionOutcome,equal] using {ns}.complete j m']
        body += ['',f'theorem coverageAll{order} : Covers {order} {len(targets)} W868.SevenFamily.table{order} :=',
            f'  advance (old := W868.SevenFamily.table{n}) '+('initial' if order==1 else f'coverageAll{n}')+f' allSteps{order}',
            '','end W868.NineCatalogue']
        imports=[x[0] for x in blocks]+([] if order==1 else [f'AllCatalogueCoverage{n}'])
        sources.append(write(output,name,imports,'\n'.join(body),[f'W868.NineCatalogue.coverageAll{order}']))
    manifest={'source_levels':[len(x) for x in levels],'transition_count':sum(len(rows)*(1<<n) for n,rows in enumerate(certificate['transitions'])),
        'batch_size':batch_size,'sources':sources}
    p=output/'lower-catalogue-manifest.json';p.write_text(json.dumps(manifest,indent=2)+'\n')
    print(json.dumps({'manifest':str(p),'source_count':len(sources),'bytes':sum(s['bytes'] for s in sources),'transition_count':manifest['transition_count']},indent=2))


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('certificate',type=Path);parser.add_argument('output',type=Path)
    parser.add_argument('--batch-size',type=int,default=32)
    args=parser.parse_args()
    with gzip.open(args.certificate,'rt') as f:cert=json.load(f)
    generate(cert,args.output,args.batch_size)


if __name__=='__main__':main()
