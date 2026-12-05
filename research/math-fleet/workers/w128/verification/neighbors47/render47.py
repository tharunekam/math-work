"""Generate bounded low-bit bucket modules and their complete binary covering proof."""
import argparse,gzip,json
from collections import defaultdict
from pathlib import Path
here=Path(__file__).resolve().parent
def ns(items):return '['+','.join(map(str,items))+']'
def ptree(tree):
    if tree[0]=='s':return f'(.split {tree[1]} {ptree(tree[2])} {ptree(tree[3])})'
    if tree[0]=='c':return f'(.conflict {tree[1]} {tree[2]})'
    return '(.packing ['+','.join(f'({a},{d})' for a,d in tree[1:])+'])'
def header(imports,space):
    return ['\n'.join('import '+name for name in sorted(imports)),
            'namespace FourTermInterval.NeighborPacking.'+space,
            'set_option maxRecDepth 32768\nset_option maxHeartbeats 0']
def render_bucket(i,code,items,trees):
    key=f'b{i}c{code}';prior=ns(j for j in reversed(range(i)) if code>>j&1)
    need=max(17-code.bit_count(),0);rest=32-i
    ls=[f'private def {key}Codes : List Nat := {ns(items)}',
        f'private theorem {key}Complete : Extrema.classify Extrema.caps {key}Codes {rest} {i} {prior} {code} {need} = true := by decide +kernel']
    for k,m in enumerate(items):
        w=f'{key}w{k}';ls.append(f'private def {w} : OneWitness := ⟨{m},{ptree(trees[m])}⟩')
        block=[f'private theorem {w}ok : oneOK 32 0 58 30 {w} = true := by',
               f'  change Packing.check 58 30 _ (fixed 32 0 {m} true) (fixed 32 0 {m} false) = true']
        for v in [True,False]:
            bits=ns(j for j in range(32) if bool(m>>j&1)==v)
            block.append(f'  rw [show fixed 32 0 {m} {str(v).lower()} = {bits} from by decide +kernel]')
        block.append('  decide +kernel');ls.append('\n'.join(block))
    if items:
        names=[f'{key}w{k}' for k in range(len(items))]
        ls.append(f'private def {key}Table : List OneWitness := {ns(names)}')
        ls.append(f'private theorem {key}OK : {key}Table.all (oneOK 32 0 58 30) = true := by\n  simp only [{key}Table, List.all_cons, List.all_nil, '+', '.join(w+'ok' for w in names)+', Bool.and_true]')
        ls.append(f'private theorem {key}Map : {key}Table.map OneWitness.code = {key}Codes := by decide +kernel')
    block=[f'theorem {key} : DenseBranch {i} {code} := by','  intro s free dense bits',
           f'  have num := known_prefix_count bits',
           f'  have constantCount : count ({code} : Nat).testBit 0 {i} = {code.bit_count()} := by decide +kernel',
           f'  have split : count s 0 32 = count s 0 {i} + count s {i} {rest} := count_append s 0 {i} {rest}',
           f'  have enough : {need} ≤ count s {i} {rest} := by omega',
           '  have sub : Free s 32 := by\n    intro a d hd hi\n    exact free a d hd (by omega)',
           f'  have membership := prefix_member sub (by decide : {i}+{rest}=32) bits (known_prefix_yes bits (priorCheck := by decide +kernel)) enough {key}Complete'.replace('priorCheck :=','checked :=')]
    if items:
        block.extend([f'  rw [← {key}Map] at membership',f'  exact fromOne membership {key}OK (by decide) free (Extrema.mask_testBit s 0 32)'])
    else:
        block.append(f'  simp only [{key}Codes, List.not_mem_nil] at membership')
    ls.append('\n'.join(block));return ls
def build(dest,only,group):
    data=json.loads(gzip.decompress((here/'near47-cases.json.gz').read_bytes()))
    trees=dict(data['width32_at_least17'])
    plan=json.loads(gzip.decompress((here/'prefix-plan.json.gz').read_bytes()))
    buckets=plan['buckets']; lookup={};pending={}
    for ix,(i,c,n,items) in enumerate(buckets):
        name=f'DenseBucket{ix//group:04}'
        lookup[i,c]=(name,f'b{i}c{c}')
        if only is None or only==ix//group:
            pending.setdefault(name,header(['DenseBranches'],name)).extend(render_bucket(i,c,items,trees))
    dest.mkdir(exist_ok=True,parents=True)
    for name,parts in pending.items():
        (dest/(name+'.lean')).write_text('\n\n'.join(parts+['end FourTermInterval.NeighborPacking.'+name])+'\n')
    distributors={}
    def join(i,c,main=False):
        if (i,c) in lookup:
            name,term=lookup[i,c];return name+'.'+term,{name}
        if i==8 and not main:
            name='DenseGroup'+str(c).zfill(3);expr,deps=join(i,c,True)
            distributors[name]=(i,c,expr,deps);return name+'.joined',{name}
        assert i<32,(i,c)
        off,mods=join(i+1,c)
        full=c|1<<i
        bad=next((d for d in range(1,i//3+1) if all((c>>(i-j*d))&1 for j in [1,2,3])),None)
        if bad:
            a=i-3*bad
            on=f'(conflict_dense (width:={i+1}) (code:={full}) (a:={a}) (d:={bad}) (by decide) (by decide) (by decide) (by decide +kernel))'
        else:
            on,z=join(i+1,full);mods=mods|z
        return f'(split_dense {off} {on})',mods
    all_expr,all_dependencies=join(0,0)
    distributors['DenseAll']=(0,0,all_expr,all_dependencies)
    for name,(i,c,expr,deps) in distributors.items():
        ls=header(deps|{'DenseBranches'},name)
        ls.append(f'theorem joined : DenseBranch {i} {c} :=\n  {expr}')
        if name=='DenseAll':
            ls.extend(['theorem leftDense {s : Nat → Bool} (h : Free s 58) (h17 : 17 ≤ count s 0 32) : count s 0 58 ≤ 30 := finish_dense joined h h17','#print axioms leftDense'])
        ls.append('end FourTermInterval.NeighborPacking.'+name)
        if only is None:(dest/(name+'.lean')).write_text('\n\n'.join(ls)+'\n')
    return {'buckets':len(buckets),'bucket_modules':(len(buckets)+group-1)//group,'join_modules':len(distributors)}
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('output',type=Path);p.add_argument('--only',type=int);p.add_argument('--group',type=int,default=12);a=p.parse_args()
    print(build(a.output,a.only,a.group))
