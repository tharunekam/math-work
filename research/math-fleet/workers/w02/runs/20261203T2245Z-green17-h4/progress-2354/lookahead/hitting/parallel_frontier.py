"""Single-writer, bounded parallel continuation. In-flight cubes stay in the durable pending list."""
from pathlib import Path
import hashlib, json, os, subprocess, sys, time, fcntl
from continue_frontier import partition

ROOT=Path(__file__).resolve().parent
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    lane=ROOT/sys.argv[1];formula=Path(sys.argv[2]).resolve();seconds=int(sys.argv[3]);workers=int(sys.argv[4]);span=int(sys.argv[5])
    assert 1<=workers<=3 and 1<=span<=300
    binary=Path(os.environ.get('H4_SOLVER_BIN',ROOT/'simd/hitting-simd')).resolve()
    solver={'name':binary.name,'sha256':digest(binary)}
    formula_hash=digest(formula);deadline=time.monotonic()+seconds
    preferred=tuple(map(int, (ROOT/'root-tail/cube-276.txt').read_text().split()))
    state=lane/'state.json'
    with (lane/'writer.lock').open('a+') as lock:
        fcntl.flock(lock.fileno(),fcntl.LOCK_EX|fcntl.LOCK_NB)
        data=json.loads(state.read_text())
        # On recovery, stale flight hints can be cleared: those cubes were never removed from pending.
        data['in_flight']=[]
        serial=data.get('parallel_serial',0)
        def save():
            tmp=lane/'parallel-state.new';tmp.write_text(json.dumps(data,separators=(',',':'))+'\n');tmp.replace(state)
        save()
        flight={}
        try:
          while data['pending'] and (deadline-time.monotonic()>1.5 or flight):
            while len(flight)<workers and deadline-time.monotonic()>1.5:
                busy={tuple(w['cube']) for w in flight.values()}
                choices=[c for c in data['pending'] if tuple(c) not in busy]
                if not choices:break
                have_focus=any(tuple(w['cube'][:len(preferred)])==preferred for w in flight.values())
                focus=[c for c in choices if tuple(c[:len(preferred)])==preferred]
                other=[c for c in choices if tuple(c[:len(preferred)])!=preferred]
                # Reserve one independent lane for the empirically lightest top-level suffix.
                chosen=(focus if focus and not have_focus else other or choices)[0]
                serial+=1;data['parallel_serial']=serial
                local=lane/f'parallel-{serial:07}'
                while local.exists():
                    serial+=1;data['parallel_serial']=serial;local=lane/f'parallel-{serial:07}'
                local.mkdir();(local/'assumptions.txt').write_text(' '.join(map(str,chosen))+'\n')
                log=local/'run.log';fp=log.open('w')
                lim=max(1,min(span,int(deadline-time.monotonic())))
                proc=subprocess.Popen([str(binary),str(formula),str(lim),'cube','assumptions.txt'],cwd=local,stdout=fp,stderr=subprocess.STDOUT)
                rec={'formula':formula.name,'formula_sha256':formula_hash,'solver':solver,'cube':chosen,'log':str(log.relative_to(lane)), 'limit_seconds':lim}
                flight[serial]={'p':proc,'out':fp,'rec':rec,'cube':chosen,'dir':local}
                data['in_flight']=[w['rec'] for w in flight.values()];save()
            if not flight:break
            ready=next((i for i,w in flight.items() if w['p'].poll() is not None),None)
            if ready is None:time.sleep(.06);continue
            w=flight.pop(ready);w['out'].close()
            rec=w['rec'];rc=w['p'].returncode;rec['exit']=rc
            if rc not in (0,10,20):raise RuntimeError((rc,rec))
            # Source cube remained pending until the complete result and any replacement frontier exist.
            if rc==20:
                data['complete_subcube_runs'].append(rec)
                data['pending'].remove(w['cube'])
            elif rc==0:
                f=json.loads((w['dir']/'last-frontier.json').read_text())
                assert f['assumptions']==w['cube']
                closed,next_pending=partition(f)
                rec['exhausted_siblings']=closed
                data['pending'].remove(w['cube']);data['pending']=next_pending+data['pending']
            else:
                data['model_log']=rec['log']
            data['iterations'].append(rec);data['in_flight']=[v['rec'] for v in flight.values()];save()
            if rc==10:break
        finally:
            for w in flight.values():
                if w['p'].poll() is None:w['p'].terminate()
                w['p'].wait();w['out'].close()
            data['in_flight']=[];save()
    print(json.dumps({'iterations':len(data['iterations']),'closed_subcube_runs':len(data['complete_subcube_runs']),'pending_including_inflight':len(data['pending']),'running':len(data['in_flight'])}))
if __name__=='__main__':main()
