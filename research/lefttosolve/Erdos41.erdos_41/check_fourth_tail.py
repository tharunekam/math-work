"""Rebuild both finite certificates and check the infinite B4 cutoff in the pinned Lean kernel."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

from build_fourth_decoder import write
from split_fourth_decoder import split
from direct_target_gap import emit
from depth15_hosted import RECEIPTS, push_file

PROBLEM=Path(__file__).resolve().parent
SOURCE=PROBLEM/'power-kernel'
FORMAL=Path(os.environ['GITHUB_WORKSPACE'])/'formal'
STAGE=Path(os.environ['RUNNER_TEMP'])/'w48-fourth-tail-kernel'
PIN='9097e2f90e66d2f6244209cb1c07f7120d17ec53'
LEAN='819816b2e0a3bf405af45ae5c7af2491d8f5bee6'
ALLOWED={'propext','Classical.choice','Quot.sound'}


def main(mode):
    assert mode in ('core','original')
    assert subprocess.check_output(['git','rev-parse','HEAD'],cwd=FORMAL,text=True).strip()==PIN
    lean=subprocess.check_output(['elan','which','lean'],cwd=FORMAL,text=True).strip()
    version=subprocess.check_output([lean,'--version'],text=True).strip()
    assert '4.33.1' in version and LEAN in version
    STAGE.mkdir(exist_ok=True)
    if mode=='core':
        write(STAGE,47)
        split(STAGE,47)
        emit(STAGE)
    libs=str(STAGE)
    if mode=='original':
        libs+=':'+subprocess.check_output(['lake','env','printenv','LEAN_PATH'],cwd=FORMAL,text=True).strip()
    env=dict(os.environ,LEAN_PATH=libs)
    sources={}
    for folder in (SOURCE,PROBLEM,PROBLEM/'extremal-kernel'):
        for path in folder.glob('*.lean'):
            assert path.stem not in sources
            sources[path.stem]=path
    for path in STAGE.glob('*.lean'):
        if path.stem not in sources:
            sources[path.stem]=path
    checked=set()
    log=[version]
    def visit(name):
        if name in checked:
            return
        checked.add(name)
        source=sources[name]
        for value in source.read_text().splitlines():
            match=re.match(r'^(?:(?:public|private|meta|all) )*import (\S+)\s*$',value)
            if match and match[1] in sources:
                visit(match[1])
        unit=STAGE/(name+'.lean')
        if unit!=source:
            shutil.copyfile(source,unit)
        digest=sha256(unit.read_bytes()).hexdigest()
        stamp=STAGE/(name+'.checked-sha256')
        if mode=='original' and stamp.exists() and stamp.read_text()==digest and (STAGE/(name+'.olean')).stat().st_size>0:
            return
        args=['-j1','-DElab.async=false','-o',name+'.olean',name+'.lean']
        header=digest+'  '+unit.name+'\nlean '+' '.join(args)
        print(header,flush=True)
        result=subprocess.run([lean,*args],cwd=STAGE,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,end='',flush=True)
        result.check_returncode()
        assert (STAGE/(name+'.olean')).stat().st_size>0
        if any(x in result.stdout for x in ('warning:','error:','sorryAx')):
            raise RuntimeError('unexpected proof diagnostic in '+name)
        for group in re.findall(r'depends on axioms:\s*\[([^\]]*)\]',result.stdout):
            if set(map(str.strip,group.split(',')))-ALLOWED:
                raise RuntimeError('unapproved axiom in '+name)
        stamp.write_text(digest)
        log.extend([header,result.stdout.rstrip()])
    target='ThreeHalvesFourthVerified' if mode=='core' else 'ThreeHalvesFourthUpstream'
    visit(target)
    text='\n'.join(log)+'\n'
    required=['ThreeHalvesFourthTail.b4_iff','ThreeHalvesFourthWindow47.finite_b4','TargetGapEightDirect.root'] if mode=='core' else ['ThreeHalvesFourthTail.condition_iff','ThreeHalvesFourthTail.bh_iff_upstream']
    assert all(("'Erdos41."+n+"'") in text for n in required)
    result={'scope':'sharp infinite fourth-order integer-part (3/2)^n cutoff at 21, '+mode,
            'source_commit':os.environ['GITHUB_SHA'],'formal_conjectures_commit':PIN,'lean':version,
            'workflow':'https://github.com/'+os.environ['GITHUB_REPOSITORY']+'/actions/runs/'+os.environ['GITHUB_RUN_ID'],
            'exit_status':0,'checked_stdout':text}
    push_file(RECEIPTS/f'three-halves-fourth-tail-{mode}-kernel.json',result,
              f'Erdos41: verify infinite B4 cutoff 21 ({mode}) in pinned Lean (root 1 sorry)')


if __name__=='__main__':
    main(sys.argv[1])
