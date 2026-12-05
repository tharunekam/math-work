"""Rebuild an original C00 closed stratum directly from the immutable endpoint inputs."""
from pathlib import Path
import argparse, json, lzma, re, shutil, subprocess, sys, tempfile
from original_c00 import BASE, TOTAL, OLD_SHA, NODES, OUT, HERE, BRIDGE, SYNTHETIC_SPLITS, compact, topology, project, wire

SPECS={
    2:{'slots':[2787,2833,2834],'prefix':'10','stage_signs':[(0,-1)],
       'stem':'H1C00OriginalNegative','prefix_module':'H1C00Negative',
       'expected_leaves':1301,'expected_policies':18590,
       'expected_source':'857faa71e1120f34d21d65110cee1c29ae93f99f51b8ff2c0ead2946dcfd3af8',
       'expected_archive':'c231521877e8274e6a1c5dec12c63fced3f0b0edf2b10a936ef240a5a4dde016'},
    4:{'slots':[4],'prefix':'110','stage_signs':[(0,1),(1,-1)],'stem':'H1C00OriginalFourth',
       'prefix_module':'H1C00Fourth','expected_leaves':1427,'expected_policies':23308}
}

def prepare(case,work):
    spec=SPECS[case];prefix=spec['prefix'];stages=[TOTAL]+[tuple(s*x for x in NODES[i]['coefficients']) for i,s in spec['stage_signs']]
    base=list(BASE)+stages
    packet=work/'partial.json';original,internal=topology()
    with packet.open('w') as out:
        out.write('{"cell":0,"pending":[],"base":'+compact(base)+',"nodes":{')
        first=True
        def put(p,n):
            nonlocal first
            if not first:out.write(',')
            first=False
            out.write(compact(p)+':'+compact(n))
        for p,n in internal.items():
            if p.startswith(prefix):put(p[len(prefix):],n)
        for i in spec['slots']:
            project(i)
            with lzma.open(OUT/f'node{i}.jsonl.xz','rt') as stream:
                for line in stream:
                    p,n=json.loads(line);assert p.startswith(prefix);put(p[len(prefix):],n)
        out.write('}}\n')
    return packet,base,stages

def emit(case,dest):
    spec=SPECS[case];stem=spec['stem'];dest.mkdir(parents=True,exist_ok=True)
    with tempfile.TemporaryDirectory() as t:
        work=Path(t);packet,base,stages=prepare(case,work);private=work/'private'
        subprocess.run([sys.executable,'-S',__file__,'--private',str(case),str(packet),str(private)],check=True)
        info=json.loads((private/'H1Cell00-compilation-receipt.json').read_bytes())
        assert info['exact']['endpoint_mixture']==spec['expected_leaves'] and info['exact']['policies']==spec['expected_policies']
        label=f'W113Vega13.C00Subtree{case}'
        body=(private/'H1Cell00.lean').read_text().replace('W113Vega13.C00',label)
        fixed=['def domain0 := roots 0 true']
        for i,v in enumerate(stages,1):
            fixed += [f'def stage{i} : Linear 13 := '+wire.vec(v),f'def domain{i} := AffineClosure.positive domain{i-1} stage{i}']
        fixed.append(f'def t0 := domain{len(stages)}')
        assert body.count('def t0 := roots 0 true')==1
        body=body.replace('def t0 := roots 0 true','\n'.join(fixed))
        body,n=re.subn(r'^theorem solved : ChildRouter\.SolvesCell 0 := .*\n','',body,flags=re.M);assert n==1
        body=body.replace('#print axioms '+label+'.solved','#print axioms '+label+'.solve0')
        assert 'theorem solved : ChildRouter.SolvesCell' not in body
        src=work/(stem+'.lean');src.write_text(body);del body
        if 'expected_source' in spec:assert wire.digest(src)==spec['expected_source']
        chunks=work/'modules'
        subprocess.run([sys.executable,'-S',str(HERE/'stream_split_emitted.py'),str(src),str(chunks),'--prefix',spec['prefix_module'],'--entry',stem,'--leaves','24','--bytes','120000'],check=True)
        audit=json.loads(subprocess.check_output([sys.executable,'-S',str(BRIDGE/'verify_emitted.py'),str(chunks)]))
        actual=audit['checked'][label.split('.')[-1]]
        assert actual['leaves']==spec['expected_leaves'] and actual['policies']==spec['expected_policies']
        archive=dest/(stem+'-modules.tar.xz');shutil.copyfile(work/'modules.tar.xz',archive)
        if 'expected_archive' in spec:assert wire.digest(archive)==spec['expected_archive']
        physical=[tuple(map(int,z.split(','))) for z in re.findall(r'^def l\d+ : Linear 13 := !\[([^\]]+)\]$',src.read_text(),re.M)]
        assert all(len(set(v))>1 for v in physical)
        record={'whole_cell':False,'original_W22_source':OLD_SHA,'subtree':case,'source_sha256':wire.digest(src),
                'archive_sha256':wire.digest(archive),'archive_bytes':archive.stat().st_size,'literal_replay':audit,
                'conditional_theorem':label+'.solve0','fixed_domain_rows':[list(v) for v in stages],
                'synthetic_splits':[],'normalized_parent_synthetic_splits':SYNTHETIC_SPLITS,
                'physical_splits_scanned':len(physical),'kernel_checked':False}
        (dest/(stem+'-receipt.json')).write_text(json.dumps(record,indent=2)+'\n')
        print(json.dumps(record))

if __name__=='__main__':
    if len(sys.argv)==5 and sys.argv[1]=='--private':
        case=int(sys.argv[2]);cfg=SPECS[case]
        stages=[TOTAL]+[tuple(s*x for x in NODES[i]['coefficients']) for i,s in cfg['stage_signs']]
        wire.getbase=lambda c:list(map(list,BASE+stages))
        with open(Path(sys.argv[3]).parent/'compiler.log','w') as log:
            import contextlib
            with contextlib.redirect_stdout(log):wire.compile_packet(Path(sys.argv[3]),Path(sys.argv[4]),compress_canonical=True,mapped_input=True)
    else:
        ap=argparse.ArgumentParser();ap.add_argument('case',type=int,choices=tuple(SPECS));ap.add_argument('destination',type=Path)
        a=ap.parse_args();emit(a.case,a.destination)
