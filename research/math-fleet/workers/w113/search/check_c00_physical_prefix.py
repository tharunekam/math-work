"""Exercise both C00 source routes on one authentic certified physical subproblem."""
from fractions import Fraction
import argparse,hashlib,importlib.util,json,lzma,os,re,shutil,subprocess,sys,tempfile
from math import gcd,lcm
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import compile_hosted_cell as wire


def smoke(file,worker,tools,driver,checker,dest):
    raw=file.read_bytes();proof=json.loads(lzma.decompress(raw))
    assert proof['schema']=='w113-physical-prefix-v1' and proof['cell']==0 and proof['base']==wire.getbase(0)
    route=[(m,s) for m,s in proof['ordered_half_mass_assumptions']]
    p=min((p for p,n in proof['nodes'].items() if n['kind']=='endpoint_mixture'),key=lambda p:(len(p),p))
    route += [(proof['nodes'][p[:i]]['mask'],s=='1') for i,s in enumerate(p)]
    leaf=proof['nodes'][p];spec=importlib.util.spec_from_file_location('c00release',driver);helper=importlib.util.module_from_spec(spec);spec.loader.exec_module(helper)
    dest.mkdir(exist_ok=True,parents=True);checks=[]
    for total in (False,True):
        w=dest/('mass' if total else 'direct');release=helper.prepare(worker,tools,w)
        source=w/'vega113-compute/hosted-cells/C00';mods=source/'modules';mods.mkdir(parents=True);N=13
        ns='W113Vega13.C00';forms=list(map(tuple,proof['base']));mapping=list(range(len(forms)));lines=[f'namespace {ns}','open QuadraticCertificate FlatCases','def t0 := roots 0 true'];current=0;unused=1
        if total:allsteps=[(8191,True)]+route
        else:allsteps=route
        for ix,(mask,positive) in enumerate(allsteps):
            L=tuple(2*((mask>>j)&1)-1 for j in range(N));left,right=unused,unused+1;unused+=2
            lines += [f'def l{current} : Linear 13 := {wire.vec(L)}',f'def t{left} := AffineClosure.positive t{current} l{current}',f'def t{right} := AffineClosure.negative t{current} l{current}']
            actual=L if positive else tuple(-v for v in L);current=left if positive else right
            if actual not in forms[38:]:forms.append(actual)
            projected=forms.index(actual,38)
            if not total or ix:mapping.append(projected)
        ctx='\n'.join(lines+[f'end {ns}',''])+'\n';(mods/'H1C00Contexts.lean').write_text(ctx)
        cert=wire.aff(leaf,tuple(forms),tuple(mapping));P=cert['policies'];T=cert['nonnegative_terms'];scale=lcm(*(4//gcd(4,z['numerator']) for z in P));bound=sum((scale*z['numerator']//4)*(4+25*sum(sum(map(abs,r)) for r in z['coefficients'])**2) for z in P)
        maximum=max(sum(map(abs,r)) for r in forms)
        for z in T:
            assert z['kind']!='density'
            bound+=scale*z['numerator']*(maximum if z['kind']=='linear_product' else sum(map(abs,z['linear_coefficients'])))**2
        e={'id':current,'kind':'affine_selector','certificate':cert}
        big=wire.emit_cell({'outer_cell':0,'root':current,'nodes':[e]},{current:{'minimal_scale':scale,'minimal_guard_bits':(2*bound+1).bit_length()}})[0]
        begin=f'namespace {ns}.N{current}\n';end=f'end {ns}.N{current}\n'
        body=big[big.index(begin):big.index(end)+len(end)]
        entry=f'theorem solve{current} : AffineWireTree.Solves t{current} goal := N{current}.conclusion'
        (source/'H1Cell00.lean').write_text('import H1Bridge\n\n'+ctx+body+'\n'+f'namespace {ns}\nopen FlatCases\n'+entry+f'\nend {ns}\n')
        env=dict(os.environ,VEGA_REGION='0',VEGA_DEST=str(w/'official'),VEGA_PAIR_LEMMAS=str(release/'pair-lemmas.lean'));env.pop('VEGA_NEGATIVE00_SOURCE',None)
        runner="""from pathlib import Path
import geo_terminals as T,json
G=T.geo;route=json.loads(Path('route.json').read_bytes());expected=json.loads(Path('leaf.json').read_bytes());node=G.start;path=[];tid=G.rid0+'.H4';out=T.destroot;files=[]
assert G.target_number==4 and not G.negative_source
for mask,side in route:
 assert G.maskof(node)==mask
 rid,text,children=G.generate(node,path,tid,int(tid.rsplit('.H',1)[1]),set())
 f=out/'reductions'/(rid+'.lean');f.write_text(text);files.append(str(f.relative_to(out)))
 ordinal=0 if side else 1
 node,path=children[ordinal];tid=rid+'.H'+str(ordinal+1)
assert node==expected and all(v[0]!=8191 for v in path)
f=out/'proofs'/(tid+'.lean');f.write_text(T.render(node,path,tid));files.append(str(f.relative_to(out)))
Path('sample.json').write_text(json.dumps({'terminal':tid,'root':G.rid0+'.H4','normalizer':G.mass_prefix,'files':files,'path':path}))
"""
        (release/'smoke_runner.py').write_text(runner);(release/'route.json').write_text(json.dumps(route));(release/'leaf.json').write_text(json.dumps(current))
        subprocess.run([sys.executable,'-S','smoke_runner.py'],cwd=release,env=env,check=True)
        res=json.loads((release/'sample.json').read_bytes());assert res['root']==helper.TARGET and res['normalizer']==total and [(k,s) for k,s in res['path']]==route
        official=w/'official'
        for src in (release/'reductions').glob('*.lean'):
            shutil.copyfile(src,official/'reductions'/src.name)
        for count in range(1,len(helper.PREFIX.split('.'))+1):
            stem='.'.join(helper.PREFIX.split('.')[:count])+'.lean'
            src=checker/'reductions'/stem
            if src.is_file() and not (official/'reductions'/stem).exists():
                shutil.copyfile(src,official/'reductions'/stem)
        all_lints=[]
        for name in res['files']:
            z=subprocess.run([sys.executable,'-I',str(checker/'tools/lint.py'),name,str(checker/'data/catalog.json')],cwd=w/'official',capture_output=True)
            test=json.loads(z.stdout)
            assert test.get('ok'),(name,test.get('errors'))
            all_lints.append(name)
        terminal=(w/'official'/res['files'][-1]).read_text()
        assert re.search(r'theorem OMA.solution : OMA\.R_',terminal) and 'intro w cut ' in terminal and 'hseven' not in terminal
        assert ('using (weights_mass w hw).symm' in terminal)==total
        assert not re.search(r'(?:cut|hpos|hneg) 8191\b',terminal)
        assert max((w/'official'/n).stat().st_size for n in all_lints)<=524288
        checks.append({'physical_root':res['root'],'terminal':res['terminal'],'normalizer':total,'leaf_node':current,'leaf_policies':len(P),'physical_signed_path':res['path'],'lint_passing_files':len(all_lints),'largest_source_bytes':max((w/'official'/n).stat().st_size for n in all_lints),'terminal_sha256':helper.digest(w/'official'/all_lints[-1]),'physical_scope':'the selected certified leaf; sibling subproblems are deliberately open in this regression fixture'})
    assert checks[0]['terminal']==checks[1]['terminal'] and checks[0]['physical_signed_path']==checks[1]['physical_signed_path']
    out={'source_commit':proof['source_commit'],'source_prefix_arc_sha256':helper.sha(raw),'source_root_prefix':proof['source_path'],'selected_relative_path':p,'original_leaf_kind':'endpoint_mixture','original_exact_quadratic_identities':91,'whole_cell_proof_generated':False,'test_cases':checks}
    (dest/'C00-physical-generator-smoke.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('prefix',type=Path);p.add_argument('worker',type=Path);p.add_argument('tools',type=Path);p.add_argument('driver',type=Path);p.add_argument('checker',type=Path);p.add_argument('destination',type=Path);a=p.parse_args();smoke(*(x.resolve() for x in (a.prefix,a.worker,a.tools,a.driver,a.checker,a.destination)))
