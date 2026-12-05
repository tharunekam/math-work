"""Rebuild and replay the whole exact-40 numerical sweep using bounded workspace."""
import argparse,hashlib,json,os,shutil,subprocess,tempfile,time
from pathlib import Path
D=Path(__file__).resolve().parent
EXPECTED={21:8281508,22:265779,23:2892,24:2,25:0}
def run(result,limit):
    manifest={'method':'For each possible dense half size, stream its 45-position 4AP-free masks to the exact suffix checker.',
        'scope':'Independent exhaustive C++ replay. A Lean kernel verdict is recorded separately.',
        'compiler':subprocess.check_output(['g++','--version'],text=True).splitlines()[0],
        'classes':[],'sources':{}}
    with tempfile.TemporaryDirectory(dir=result.parent) as tmp:
        work=Path(tmp)
        for inp,out in [(D.parent/'extreme45.cpp','enumerate'),(D/'fast_suffix.cpp','suffix')]:
            manifest['sources'][inp.name]=hashlib.sha256(inp.read_bytes()).hexdigest()
            subprocess.run(['g++','-O3','-std=c++20','-march=native',str(inp),'-o',str(work/out)],check=True,timeout=60)
        events=work/'masks.fifo';os.mkfifo(events)
        for k,count in EXPECTED.items():
            t=time.monotonic()
            if k==25:
                info=json.loads(subprocess.check_output([str(work/'enumerate'),os.devnull,'25'],text=True,timeout=limit))
                assert info['patterns']==0
                row={'size':k,'prefixes':info}
            else:
                with (work/'l.json').open('w') as l,(work/'r.json').open('w') as r:
                    read=subprocess.Popen([str(work/'suffix'),str(events),str(41-k)],stdout=r)
                    write=subprocess.Popen([str(work/'enumerate'),str(events),str(k)],stdout=l)
                    try:
                        write.wait(timeout=limit)
                        read.wait(timeout=max(1,limit-(time.monotonic()-t)))
                    finally:
                        for process in [write,read]:
                            if process.poll() is None:process.kill();process.wait()
                    assert write.returncode==0 and read.returncode==0
                left=json.loads((work/'l.json').read_text());right=json.loads((work/'r.json').read_text())
                assert left['patterns']==right['patterns']==count and right['extensions']==0
                row={'size':k,'prefixes':left,'suffixes':right}
            row['wall_seconds']=round(time.monotonic()-t,3)
            manifest['classes'].append(row)
            print(json.dumps(row),flush=True)
    manifest['conclusion']='A 41-point selection cannot have a first or reflected second half of size 21 or greater; a selection with both half sizes at most 20 has at most 40 points.'
    result.write_text(json.dumps(manifest,indent=2)+'\n')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--result',type=Path,required=True);p.add_argument('--seconds-per-class',type=float,default=180)
    a=p.parse_args();run(a.result.resolve(),a.seconds_per_class)
