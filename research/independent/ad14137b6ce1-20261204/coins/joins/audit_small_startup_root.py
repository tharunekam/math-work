"""Recompute the frozen 457-row startup without rewriting the author's receipt."""
from pathlib import Path
import hashlib,json
from verify_sequential_startup import replay

HERE=Path(__file__).resolve().parent


def main():
    expected=json.loads((HERE/'sequential-startup-through-15.json').read_text())
    for p,h in expected['input_sha256'].items():
        assert hashlib.sha256((HERE/p).read_bytes()).hexdigest()==h,p
    # JSON normalizes the integer dimension keys to their serialized strings.
    actual=json.loads(json.dumps(replay(15,True)))
    assert actual==expected['rows']
    count=sum(len(t) for t in actual.values())
    assert count==457
    names=['audit_small_startup_root.py','verify_sequential_startup.py','sequential-startup-through-15.json',
           'SLOPED_CENTER_BRIDGE_AUDIT.md','sloped-center-bridge-audit.json','PHYSICAL_WINDOWS_AUDIT.md']
    report={'scope':'root integration replay of heights 10 through 15',
            'root_solved':False,'lean_certificate':False,'rows_recomputed':count,
            'endpoint_rooms':{h:t[str(min(map(int,t)))]['room'] for h,t in actual.items()},
            'input_sha256':{p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in names}}
    (HERE/'small-startup-root-audit.json').write_text(json.dumps(report,indent=2)+'\n')
    print('All',count,'exact room rows matched the frozen receipt.')


if __name__=='__main__':main()
