"""Extract the selected options in the archived h80--327 finite gate replay.

The original runner writes only aggregate rows and the SHA-256 of its choice
trace. This tool inserts one observer, lets the original runner recompute all
choices, compares its complete output with the frozen receipt, and run-length
encodes the options. The records identify one proof witness at each stage.
"""
import argparse
import gzip
import hashlib
import io
import json
import sys
import tempfile
from contextlib import redirect_stdout
from functools import cache
from pathlib import Path

HERE=Path(__file__).resolve().parent
JOINS=HERE.parents[1]/'joins'
ARCHIVE=JOINS/'finite-pressure-slab-80-327-step1.json'
RUNNER=JOINS/'finite_pressure_slab.py'
HASH=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
TESTS=(36,32,29,26,24,22,20,18,16,14,12,10,8,6,4,2)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--dest',type=Path,default=HERE/'slab-gate-runs-80-327.json.gz')
    args=ap.parse_args()
    archive=json.loads(ARCHIVE.read_bytes())
    assert HASH(RUNNER)==archive['source_sha256']
    names=sorted(archive['pressure_input_sha256'])
    pressure={}
    for idx,name in enumerate(names,1):
        path=JOINS/name
        assert HASH(path)==archive['pressure_input_sha256'][name]
        data=json.loads(path.read_bytes())
        for row in data['rows']:
            pressure.setdefault(row['l'],[]).append((idx,data['tilt'],int(row['pressure_hex'],16)))
    @cache
    def selected_source(h,l):
        universal=((1<<25)*237**l)//(20**l << (12*h))
        options=[(universal,0)]+[(p>>(t*(h-1)),i) for i,t,p in pressure.get(l,())]
        return min(options)
    groups=[]
    gate_counts=[0,0]
    def capture(h,s,key,M,bad):
        if not groups or groups[-1][0]!=h:
            groups.append([h,s,[]])
        c,kind,l=key
        ci=TESTS.index(c)
        if kind=='bridge':
            assert l==min(s-c-2,(15*h+3)//4-6)
            code=ci<<6
            gate_counts[0]+=1
        else:
            assert kind=='separated'
            offset=l-(M.bit_length()+1)
            assert 0<=offset<=5
            true_value,source=selected_source(h,l)
            assert source<8 and bad(l)==true_value
            code=(ci<<6) | ((offset+1)<<3) | source
            gate_counts[1]+=1
        runs=groups[-1][2]
        if runs and runs[-1][1]==code:
            runs[-1][0]+=1
        else:
            runs.append([1,code])
    text=RUNNER.read_text()
    needle='            trace.update('
    assert text.count(needle)==1
    text=text.replace(needle,'            capture(h,s,key,M,bad)\n'+needle)
    needle="dest=HERE/f'finite-pressure-slab-"
    assert text.count(needle)==1
    text=text.replace(needle,"dest=output_directory/f'finite-pressure-slab-")
    with tempfile.TemporaryDirectory() as d:
        target=Path(d)
        scope={'__name__':'fixed_replay','__file__':str(RUNNER),'capture':capture,'output_directory':target}
        exec(compile(text,str(RUNNER),'exec'),scope)
        saved=sys.argv
        try:
            sys.argv=[str(RUNNER),'80','327']
            with redirect_stdout(io.StringIO()):
                scope['main']()
        finally:
            sys.argv=saved
        assert json.loads((target/ARCHIVE.name).read_bytes())==archive
    assert sum(gate_counts)==309876
    assert sum(sum(n for n,_ in runs) for _,_,runs in groups)==309876
    data={'scope':'fixed choices in the archived finite pressure slab',
          'source_sha256':HASH(RUNNER),'receipt_sha256':HASH(ARCHIVE),
          'trace_sha256':archive['trace_sha256'],'pressure_names':names,'loss_choices':TESTS,
          'mode_counts':{'bridge':gate_counts[0],'separated':gate_counts[1]},
          'height_runs':groups}
    payload=json.dumps(data,separators=(',',':')).encode()
    args.dest.write_bytes(gzip.compress(payload,mtime=0))
    print('rows',sum(gate_counts),'runs',sum(len(r) for _,_,r in groups),
          'bytes',args.dest.stat().st_size,'sha256',HASH(args.dest),flush=True)
if __name__=='__main__':
    main()
