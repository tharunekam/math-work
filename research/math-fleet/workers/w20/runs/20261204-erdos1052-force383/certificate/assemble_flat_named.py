"""Materialize all named split states as three literal fields, independent of parents.

Only named split declarations and their local child-vector aliases change. The
existing vector constructors, checked split equalities, and group/sibling
combinators are retained, so literal states still have to fit the parent vector
both at type checking and in the evaluated split proof. No nested suffix table
is necessary. The off-chain field replay does not replace either kernel check.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace
import argparse,json,re
import assemble_masked_zero as Z
import assemble_solution as A
from generate_linear_plan import state_literal
from prune_grouped_prelude import PLAN

C=Path(__file__).resolve().parent;R=C.parent;W=R.parent
BASE=R/'assembled/both-masked-zero-prefix-slices96'
EXPECTED='f5252eb578da271f4317e5166f7c3b79158735e07a84a63a52bc218f35aadbf2'
END='end FleetCertificate.ForestChunks';DECL=re.compile(r'(?m)^private def ([ab])(\d+) := child ([ab])(\d+) (\d+) (\d+)$')
sha=lambda x:sha256(x).hexdigest()

def rewrite(body,trees,flat):
    tby={('a' if t.label=='no281' else 'b'):t for t in trees};vectors=re.findall(r'^private def (c[ab][0-9]+) := cv ',body,re.M)
    mapped={n:'v'+str(i) for i,n in enumerate(vectors)};assert len(mapped)==len(vectors)
    assert not re.search(r'(?<![.\w])v\d+(?!\w)',body)
    renamed=re.sub(r'(?<![.\w])c[ab]\d+(?!\w)',lambda m:mapped[m[0]],body)
    vector_savings=len(body.encode())-len(renamed.encode());hist=Counter();depth={('a',0):0,('b',0):0};seen=[]
    def explicit(m):
        tag,ix,other,px,rr,aa=m.groups();i,j,r,a=map(int,(ix,px,rr,aa));assert tag==other;t=tby[tag];qs,v,N=t.states[i];ps,w,lo=t.states[j]
        assert i in t.kids[j] and r==qs[0] and v==w+a and N==r+1 and (r+1)%2**a==0
        d=(r+1)//2**a;rest=[]
        for p in ps:
            if p>1 and d%p==0:d//=p
            else:rest.append(p)
        assert d==1 and [r,*rest]==list(qs)
        depth[tag,i]=1+depth[tag,j];hist[depth[tag,i]]+=1;seen.append([tag,i,j,list(qs),v,N])
        if not flat:return m[0]
        return f'private def {tag}{i} := st ['+','.join(map(str,qs))+f'] {v} {N}'
    out=DECL.sub(explicit,renamed);anchor='private def '+('a' if 'a' in tby else 'b')+'0 : State :=';assert out.count(anchor)==1
    out=out.replace(anchor,'private def st := State.mk\n'+anchor,1)
    assert (' := child ' not in out) if flat else True
    # The generated numerical proofs, their opcode literals and the structural
    # coverage operations are identical after undoing only private vector names.
    before=[l for l in body.splitlines() if l.startswith('private theorem h')]
    inverse={v:k for k,v in mapped.items()};after=[re.sub(r'(?<![.\w])v\d+(?!\w)',lambda m:inverse[m[0]],l) for l in out.splitlines() if l.startswith('private theorem h')]
    assert before==after
    return out,{'named_nonroot_splits':len(seen),'max_former_parent_depth':max(hist,default=0),'former_parent_depth_histogram':dict(hist),'flat_field_rows_sha256':sha(json.dumps(seen,separators=(',',':')).encode()),'all_literal_states_match_original_parent_transitions':True,'all_split_proof_expressions_unchanged_up_to_private_vector_names':True,'vectors_compacted':len(vectors),'vector_name_bytes_saved':vector_savings,'proofs':len(before)}

def main():
    original=(BASE/'proof.lean').read_bytes();assert sha(original)==EXPECTED
    text=original.decode();prefix,tail=text.split(PLAN,1);forest,ending=tail.split(END,1);body=PLAN+forest+END
    _,_,head,_,_,trees=Z.inputs();new,metrics=rewrite(body,trees,True);raw=(prefix+new+ending).encode();assert len(raw)<=A.LIMIT
    dest=R/'assembled/both-masked-zero-prefix-slices96-flat';dest.mkdir(exist_ok=True);(dest/'proof.lean').write_bytes(raw);req=json.loads((BASE/'request.json').read_text());req['proof_sha256']=sha(raw);(dest/'request.json').write_text(json.dumps(req,indent=2)+'\n');(dest/'elan-init.sh').write_bytes((BASE/'elan-init.sh').read_bytes())
    summary={'status':'PREPARED_NOT_KERNEL_CHECKED','source_bytes':len(raw),'source_sha256':sha(raw),'remaining_size_bytes':A.LIMIT-len(raw),'parent_sha256':EXPECTED,'static_screen':A.static_checks(raw.decode()),'exact_prelude_unchanged':True,'exact_OMA_solution_tail_unchanged':True,'reproduce':'python w20-force383/certificate/assemble_flat_named.py','generator_sha256':sha(Path(__file__).read_bytes()),'effects':metrics,'research':[]}
    t=trees[0];i=1;stop=t.tails[i];v=SimpleNamespace(label=t.label,code=t.code[i:stop],digest=sha(t.code[i:stop]),states={k-i:x for k,x in t.states.items() if i<=k<stop},tails={k-i:x-i for k,x in t.tails.items() if i<=k<stop},kids={k-i:[j-i for j in js] for k,js in t.kids.items() if i<=k<stop});assert len(v.code)==593
    treebody,coverage,_=Z.forest([v],head,96,False);treebody=treebody.replace('private def a0 : State := no383Initial','private def a0 : State := '+state_literal(v.states[0])).replace('no383_initial_absent','no281_child751_absent');research_head=Z.research_prelude();rowdata=[]
    for flat in (False,True):
        modified,outcome=rewrite(treebody,[v],flat);tag='literal' if flat else 'chained';folder=W/'verifier-w20'/('named-state-'+tag+'-751');folder.mkdir(exist_ok=True)
        source=(research_head+modified+'\n#print axioms FleetCertificate.ForestChunks.no281_child751_absent\nend\n').encode();(folder/'probe.lean').write_bytes(source)
        template=W/'verifier-w20/zero-scan-fast-child751';request=json.loads((template/'probe_request.json').read_text());request.update(source_sha256=sha(source),timeout_seconds=300,purpose='Matched 593-node ordered residual proof, with '+tag+' named split states; Mathlib-only prelude, zero/adaptive leaf tags, masked children, and identical prefix-coded obligations.',requested_helper_axiom_reports=['FleetCertificate.ForestChunks.no281_child751_absent']);(folder/'probe_request.json').write_text(json.dumps(request,indent=2)+'\n')
        for n in ('driver.py','probe_driver.py','elan-init.sh'):(folder/n).write_bytes((template/n).read_bytes())
        checked=Z.prepare_local(folder);report={'directory':str(folder.relative_to(W)),'source_sha256':sha(source),'source_bytes':len(source),'root_state':v.states[0],'slice':[i,stop],'nodes':len(v.code),'opcodes_sha256':v.digest,'prepare_exit_code':checked['exit_code'],'status':'PREPARE_PASSED_NOT_KERNEL_CHECKED','effects':outcome};(folder/'manifest.json').write_text(json.dumps(report,indent=2)+'\n');summary['research'].append(report);rowdata.append(modified)
    def stripped(x):return re.sub(r'(?m)^private def a\d+ := (?:st \[|child a).*$', '<same named state definition>',x)
    assert stripped(rowdata[0])==stripped(rowdata[1]);summary['comparison_diff_only_named_state_definitions']=True
    (dest/'manifest.json').write_text(json.dumps(summary,indent=2)+'\n');print(json.dumps({'dir':str(dest.relative_to(W)),'source_bytes':len(raw),'source_sha256':sha(raw),'spare':A.LIMIT-len(raw),'named_nonroot':metrics['named_nonroot_splits'],'max_parent_depth':metrics['max_former_parent_depth'],'comparison':[{k:r[k] for k in ('directory','source_bytes','source_sha256','prepare_exit_code')} for r in summary['research']]},indent=2))
if __name__=='__main__':main()
