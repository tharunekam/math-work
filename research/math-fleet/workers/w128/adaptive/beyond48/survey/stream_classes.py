"""Stream one density class into the small-window suffix checker with a time limit."""
import argparse,json,os,subprocess,time
from pathlib import Path
HERE=Path(__file__).resolve().parent
def check(k,seconds):
    pipe=HERE/f'stream{k}.fifo'
    if pipe.exists():pipe.unlink()
    os.mkfifo(pipe)
    started=time.monotonic();raw=HERE/f'full{k}-raw.json';rpt=HERE/f'full{k}-enumeration.json'
    with raw.open('w') as out,rpt.open('w') as other:
        reader=subprocess.Popen([str(HERE/'fast_suffix'),str(pipe),str(41-k)],stdout=out)
        writer=subprocess.Popen([str(HERE/'sample45'),str(pipe),str(k)],stdout=other)
        try:
            writer.wait(timeout=seconds)
            reader.wait(timeout=max(1,seconds-(time.monotonic()-started)))
        except subprocess.TimeoutExpired:
            writer.kill();reader.kill();writer.wait();reader.wait()
            raise
        finally:pipe.unlink(missing_ok=True)
    if writer.returncode or reader.returncode:raise RuntimeError('enumeration or right checker failed')
    a=json.loads(raw.read_text());b=json.loads(rpt.read_text())
    assert b['size']==k and a['patterns']==b['patterns'] and not a['extensions']
    result={'prefix_size':k,'suffix_forbidden_size':41-k,'elapsed_seconds':round(time.monotonic()-started,3),
      'full_prefix_enumeration':b,'full_suffix_search':a,
      'status':'Complete compiled C++ enumeration and suffix search. A Lean proof requires a separate replay.'}
    (HERE/f'full{k}-report.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)
if __name__=='__main__':
    args=argparse.ArgumentParser();args.add_argument('size',type=int);args.add_argument('--seconds',default=175,type=float)
    a=args.parse_args();check(a.size,a.seconds)
