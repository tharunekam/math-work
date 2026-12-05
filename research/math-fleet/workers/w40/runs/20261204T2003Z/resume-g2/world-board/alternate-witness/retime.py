"""Re-time obligations from the first deletion-minimal W40 tape and independently repair each new schedule."""
import base64
from concurrent.futures import ProcessPoolExecutor
import json
import lzma
import multiprocessing
from pathlib import Path
import subprocess
import sys
import time
from zipfile import ZipFile

from physical import materialize,lean_recheck,encode
from repair import input_file
from slice import HERE,WORLD,N,FULL,emit,h,hosted

OLD=WORLD/'global-core'/'retiming'
sys.path.insert(0,str(OLD))
import reschedule

SEED=None
GEOMETRY=None
GOALS=None


def chunks(tag,data):
    b64=base64.b64encode(data).decode()
    for pos in range(0,len(b64),4096):
        print(tag,pos//4096,b64[pos:pos+4096],flush=True)


def preserve_blockers(stage,out):
    pin='e13a92be437f527340e74370194cc6b38439ca7a29b0ef2cda2c273421f6a60c'
    ep='repos/tharunekam/math-work/actions/artifacts/15914106808'
    metadata=json.loads(subprocess.check_output(['gh','api',ep]))
    assert metadata['workflow_run']['id']==47475520662 and metadata['digest']=='sha256:'+pin
    archive=stage/'blockers.zip'
    with archive.open('wb') as f:
        subprocess.run(['gh','api',ep+'/zip'],stdout=f,check=True)
    assert h(archive.read_bytes())==pin
    with ZipFile(archive) as z:
        [member]=[x for x in z.namelist() if x.endswith('single-deletion-blocking-worlds.u16le.xz')]
        packed=z.read(member)
    assert h(packed)=='1d1299fdc1ac49f6ab2deec9e34b59d03301b49cfdedd9022465ca92bc802b8d'
    raw=lzma.decompress(packed)
    assert len(raw)==35161*2 and h(raw)=='f214d89277be8396484ee86ae9bee77c3d7405f8dbb0fc3980defeca3ffed05d'
    (out/'base-35161-blocking-worlds.u16le.xz').write_bytes(packed)
    chunks('W40_BLOCKER_DATA',packed)


def reorder(settings):
    t=time.monotonic()
    percent,batch,minimum=settings
    candidate,rounds=reschedule.plan(SEED,GEOMETRY,GOALS,FULL,percent,batch,minimum)
    _,candidate2=reschedule.forward(SEED,GEOMETRY,candidate,FULL)
    return dict(percent=percent,batch=batch,minimum=minimum,rounds=rounds,
                planned=len(candidate),sliced=len(candidate2),seconds=round(time.monotonic()-t,3)),candidate2


def main():
    global SEED,GEOMETRY,GOALS
    stage,out,rows,seed,original,sd,call=materialize()
    preserve_blockers(stage,out)
    assert h((OLD/'reschedule.py').read_bytes())=='51b37dd5bb2881c9f165ed05affc95be9f57ef2a9eaed2a1fa73d43f11c92a14'
    assert h((OLD.parent/'directional'/'slice_directions.py').read_bytes())=='373d1761212b047983386e94dbbba3d603811fdbe2072510b21a7dbe71420c25'
    archived=(HERE/'hosted-47475520662-keep-bits.xz').read_bytes()
    assert h(archived)=='03696d90c4e45d8b1c8562c51f487c67d9d749ab003557478a459ccfd0f7ed8e'
    bits=int.from_bytes(lzma.decompress(archived),'little')
    baseline=[j for i,j in enumerate(original) if bits & (1<<i)]
    assert len(baseline)==35161 and h(encode(baseline))=='915f89002b82437435cccf451de81d9bfe757b16896cc72b395b7102903d0645'
    GOALS,same=reschedule.forward(seed,rows,baseline,FULL)
    assert same==baseline
    SEED=seed;GEOMETRY=rows
    report=dict(initial_visits=len(original),delete_minimal_baseline=len(baseline),worlds=N,
        read_and_seed_and_original_tape_sha256=h((stage/'data.txt').read_bytes()),source_sha256=hosted.SOURCE,
        lean=hosted.VERSION,common_object_sha256=hosted.COMMON,seed_object_sha256=hosted.SEED,seed_columns_sha256=sd,
        source_obligations=len(GOALS),world_literal_obligations=sum(m.bit_count() for m in GOALS.values()),variants=[])
    print('START',len(GOALS),report['world_literal_obligations'],flush=True)
    build=['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'repair.cpp'),'-o',str(stage/'repair')]
    subprocess.run(build,check=True)
    settings=[(70,1000,96),(88,768,64),(96,768,48)]
    best=baseline;bestlabel='baseline'
    with ProcessPoolExecutor(max_workers=3,mp_context=multiprocessing.get_context('fork')) as workers:
        tasks=[workers.submit(reorder,config) for config in settings]
        for i,task in enumerate(tasks):
            stat,ranks=task.result()
            print('RETIMED',i,stat,flush=True)
            stat['input_ranks_sha256']=h(encode(ranks))
            assert len(ranks)<=52664
            stat['sliced_numeric_worlds']=emit('retimed',ranks,rows,seed,out)
            binary=stage/'problem.bin';keep=stage/'keep.bin'
            input_file(binary,rows,seed,ranks)
            begin=time.monotonic()
            proc=subprocess.Popen([str(stage/'repair'),str(binary),str(keep),str(len(ranks)),str(1307+i)],
                                  stdout=subprocess.PIPE,text=True)
            logs=[]
            for line in proc.stdout:
                print('RETIME_REPAIR',i,line.rstrip(),flush=True);logs.append(line)
            if proc.wait():raise RuntimeError('unbounded repair process failed')
            selected=keep.read_bytes()
            assert len(selected)==len(ranks) and set(selected)<=set([0,1])
            candidate=[j for j,k in zip(ranks,selected,strict=True) if k]
            stat['closed']=emit('retimed-repaired',candidate,rows,seed,out)
            stat['compiled_lean_replay']=lean_recheck(stage,out,call,candidate)
            stat.update(retained=len(candidate),rank_sha256=h(encode(candidate)),distinct_ranks=len(set(candidate)),
                        repair_seconds=round(time.monotonic()-begin,3),repair_stdout=''.join(logs))
            print('RETIMED_VERIFIED',i,stat['retained'],stat['compiled_lean_replay'],flush=True)
            report['variants'].append(stat)
            (out/'retiming.json').write_text(json.dumps(report,indent=2)+'\n')
            if len(candidate)<len(best):
                best=candidate;bestlabel=str(i)
    raw=encode(best);packed=lzma.compress(raw)
    (out/'best-ranks.txt.xz').write_bytes(packed)
    report.update(best_variant=bestlabel,visits=len(best),distinct_ranks=len(set(best)),rank_sha256=h(raw),
        archive_sha256=h(packed),archive_bytes=len(packed),compiled_lean_replay=lean_recheck(stage,out,call,best))
    (out/'retiming.json').write_text(json.dumps(report,indent=2)+'\n')
    print('W40_RETIME_REPORT '+json.dumps(report,separators=(',',':')),flush=True)
    chunks('W40_RETIME_RANKS',packed)


if __name__=='__main__':
    main()
