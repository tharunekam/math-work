"""Delete one physical visit at a time and re-prove precisely the affected worlds."""
from array import array
import base64
import json
import lzma
from pathlib import Path
import struct
import subprocess
import sys
import time

from physical import materialize, lean_recheck, encode
from slice import HERE, N, emit, h, hosted, indices


def input_file(path,rows,seed,tape):
    if sys.byteorder!='little':
        raise ValueError('the binary interchange requires little-endian uint16')
    worlds=[[] for _ in range(N)]
    for lit,mask in enumerate(seed):
        for w in indices(mask):
            worlds[w].append(lit)
    with path.open('wb') as f:
        f.write(struct.pack('<III',N,len(rows),len(tape)))
        for c in rows:
            f.write(struct.pack('<5H',len(c),*c,*([0]*(4-len(c)))))
        array('H',tape).tofile(f)
        for w in worlds:
            f.write(struct.pack('<H',len(w)))
            array('H',w).tofile(f)


def keep_bits(original,tape):
    bits=0;i=0
    for pos,x in enumerate(original):
        if i<len(tape) and x==tape[i]:
            bits|=1<<pos;i+=1
    assert i==len(tape)
    return lzma.compress(bits.to_bytes((len(original)+7)//8,'little'))


def main():
    stage,out,rows,seed,original,seed_digest,call=materialize()
    build=['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',str(HERE/'repair.cpp'),'-o',str(stage/'repair')]
    subprocess.run(build,check=True)
    pinned=(HERE/'hosted-47475217978-keep-bits.xz').read_bytes()
    assert h(pinned)=='92c74510e3da7a7ccac11481f3ec5448fecb4daca320b1dfae6075cbc7731d5c'
    kept=int.from_bytes(lzma.decompress(pinned),'little')
    tape=[j for i,j in enumerate(original) if kept & (1<<i)]
    assert h(encode(tape))=='cbc774455d63cce8e6a29e728278630bf9afc80d604acf183f453abfb0e9bf22'
    report=dict(lean=hosted.VERSION,source_sha256=hosted.SOURCE,seed_object_sha256=hosted.SEED,
      common_object_sha256=hosted.COMMON,initial_seed_columns_sha256=seed_digest,
      initial_rank_tape_sha256=h(encode(original)),input_extract_sha256=h((stage/'data.txt').read_bytes()),
      original_worlds=N,initial_visits=len(original),starting_visits=len(tape),rounds=[],
      cpp_options=build,cpp_source_sha256=h((HERE/'repair.cpp').read_bytes()))
    for i,(window,salt) in enumerate([(len(tape),1073)]):
        binary=stage/'problem.bin';selected=stage/'allowed.bin'
        input_file(binary,rows,seed,tape)
        cmd=[str(stage/'repair'),str(binary),str(selected),str(window),str(salt),str(stage/'blocking.bin')]
        began=time.monotonic()
        proc=subprocess.Popen(cmd,stdout=subprocess.PIPE,text=True)
        logs=[]
        for line in proc.stdout:
            print('REPAIR',i,line.rstrip(),flush=True);logs.append(line)
        if proc.wait()!=0:raise RuntimeError('visit repair failed')
        alive=selected.read_bytes()
        assert len(alive)==len(tape) and set(alive)<=set([0,1])
        reduced=[j for j,k in zip(tape,alive,strict=True) if k]
        worlds=emit('repair',reduced,rows,seed,out)
        log=lean_recheck(stage,out,call,reduced)
        report['rounds'].append(dict(window=window,salt=salt,input=len(tape),retained=len(reduced),closed=worlds,
            seconds=round(time.monotonic()-began,3),cpp_log=''.join(logs),compiled_lean_replay=log,
            retained_input_byte_mask_sha256=h(alive),raw_sha256=h(encode(reduced))))
        blockers=(stage/'blocking.bin').read_bytes()
        assert len(blockers)==2*len(reduced)
        ids=[w[0] for w in struct.iter_unpack('<H',blockers)]
        assert all(0<=w<N for w in ids)
        blocked=lzma.compress(blockers)
        (out/'single-deletion-blocking-worlds.u16le.xz').write_bytes(blocked)
        report['single_deletions']=dict(verified=len(ids),original_worlds_used=len(set(ids)),raw_sha256=h(blockers),
            archive_sha256=h(blocked),format='One zero-based uint16 little-endian blocking world index per final physical visit. A full independent scalar replay of the remaining visits left this world consistent.')
        tape=reduced
        payload=keep_bits(original,tape)
        raw=encode(tape);archive=lzma.compress(raw)
        (out/'schedule-ranks.txt.xz').write_bytes(archive);(out/'keep-bits.xz').write_bytes(payload)
        report.update(distinct_final_ranks=len(set(tape)),retained=len(tape),difference=len(original)-len(tape),raw_sha256=h(raw),
            archive_bytes=len(archive),archive_sha256=h(archive),compiled_lean_replay=log,keep_bits_xz_sha256=h(payload))
        (out/'replay.json').write_text(json.dumps(report,indent=2)+'\n')
        print('VERIFIED',i,len(tape),log,flush=True)
        if report['rounds'][-1]['input']==len(tape) and i>=1:break
    print('W40_SLICE_REPORT '+json.dumps(report,separators=(',',':')),flush=True)
    print('W40_SLICE_BITS '+base64.b64encode(payload).decode(),flush=True)


if __name__=='__main__':
    main()
