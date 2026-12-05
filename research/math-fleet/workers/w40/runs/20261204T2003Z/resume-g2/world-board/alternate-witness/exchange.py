"""Insert a newly enabled proof prefix at three positions, then repair all affected world proofs."""
from concurrent.futures import ProcessPoolExecutor
import json
import lzma
import multiprocessing
from pathlib import Path
import subprocess
import time

from greedy import prefix
from physical import materialize,lean_recheck,encode
from repair import input_file
from retime import chunks,reschedule
from slice import HERE,N,FULL,emit,force,h,hosted

ROWS=SEED=BASE=GOALS=None


def propose(setting):
    anchor,kind,count=setting
    board=SEED.copy()
    for j in BASE[:anchor]:
        c=ROWS[j]
        for l,m in zip(c,force(c,board,FULL),strict=True):
            board[l]|=m
    t=time.monotonic()
    inserted,progress=prefix(ROWS,board,GOALS,count,kind)
    composed=BASE[:anchor]+inserted+BASE[anchor:]
    _,reduced=reschedule.forward(SEED,ROWS,composed,FULL)
    return dict(anchor=anchor,kind=kind,extra=len(inserted),sliced=len(reduced),remaining_profile=progress,
                seconds=round(time.monotonic()-t,3)),reduced


def main():
    global ROWS,SEED,BASE,GOALS
    stage,out,ROWS,SEED,original,seed_digest,call=materialize()
    pin=json.loads((HERE/'exchange-base.json').read_bytes())
    compressed=(HERE/pin['filename']).read_bytes()
    assert h(compressed)==pin['archive_sha256']
    unpacked=lzma.decompress(compressed)
    if pin['format']=='keep-bits':
        bits=int.from_bytes(unpacked,'little')
        BASE=[j for i,j in enumerate(original) if (bits>>i)&1]
    else:
        assert pin['format']=='ranks-line'
        BASE=list(map(int,unpacked.split()))
    assert len(BASE)==pin['visits'] and h(encode(BASE))==pin['raw_sha256']
    GOALS,_=reschedule.forward(SEED,ROWS,BASE,FULL)
    report=dict(lean=hosted.VERSION,source_sha256=hosted.SOURCE,seed_object_sha256=hosted.SEED,seed_columns_sha256=seed_digest,
        common_object_sha256=hosted.COMMON,input_extract_sha256=h((stage/'data.txt').read_bytes()),baseline=pin,
        worlds=N,initial_visits=len(original),variants=[])
    subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'repair.cpp'),'-o',str(stage/'repair')],check=True)
    settings=[(0,'consolidate',10500),(len(BASE)//4,'parallel',7500),(len(BASE)//2,'alternative',5500)]
    best=BASE;best_label='baseline'
    with ProcessPoolExecutor(max_workers=3,mp_context=multiprocessing.get_context('fork')) as workers:
        jobs=[workers.submit(propose,setting) for setting in settings]
        for i,job in enumerate(jobs):
            stat,tape=job.result()
            print('EXCHANGE',i,stat,flush=True)
            stat['sliced_worlds']=emit('prefix',tape,ROWS,SEED,out)
            binary=stage/'problem.bin';allowed=stage/'allowed.bin'
            input_file(binary,ROWS,SEED,tape)
            start=time.monotonic()
            proc=subprocess.Popen([str(stage/'repair'),str(binary),str(allowed),str(len(tape)),str(1207+i)],
                stdout=subprocess.PIPE,text=True)
            lines=[]
            for line in proc.stdout:
                print('EXCHANGE_REPAIR',i,line.rstrip(),flush=True);lines.append(line)
            if proc.wait():raise RuntimeError('geometric deletion search failed')
            selected=allowed.read_bytes()
            assert len(selected)==len(tape) and set(selected)<=set([0,1])
            result=[j for j,k in zip(tape,selected,strict=True) if k]
            stat['closed']=emit('repaired',result,ROWS,SEED,out)
            stat['compiled_lean_replay']=lean_recheck(stage,out,call,result)
            stat.update(visits=len(result),rank_sha256=h(encode(result)),repair_seconds=round(time.monotonic()-start,3),
                        distinct_ranks=len(set(result)),repair_stdout=''.join(lines))
            print('EXCHANGE_VERIFIED',i,len(result),flush=True)
            report['variants'].append(stat)
            if len(result)<len(best):best=result;best_label=str(i)
            (out/'exchange.json').write_text(json.dumps(report,indent=2)+'\n')
    raw=encode(best);packed=lzma.compress(raw)
    report.update(best_variant=best_label,visits=len(best),distinct_ranks=len(set(best)),rank_sha256=h(raw),
        archive_sha256=h(packed),archive_bytes=len(packed),compiled_lean_replay=lean_recheck(stage,out,call,best))
    (out/'best-ranks.txt.xz').write_bytes(packed)
    (out/'exchange.json').write_text(json.dumps(report,indent=2)+'\n')
    print('W40_EXCHANGE_REPORT '+json.dumps(report,separators=(',',':')),flush=True)
    chunks('W40_EXCHANGE_RANKS',packed)


if __name__=='__main__':
    main()
