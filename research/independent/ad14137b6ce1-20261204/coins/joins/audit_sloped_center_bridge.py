"""Independent array-profile replay of the 15/4 bridge used for centers."""
from pathlib import Path
import hashlib,json
from audit_first_bridge import initial,reaches_end,digit,hardest

HERE=Path(__file__).resolve().parent


def capacity(d):
    old=max([min(2,d)]+[q for q,guard in ((3,7),(4,8),(5,15),(6,19)) if d>=guard])
    slope=(4*(d+5))//15
    return max(old,slope if slope>=7 else 0)


def replay(merged):
    states=frozenset({initial(merged)})
    assert all(map(reaches_end,states))
    history={};peak=1
    for d in range(2,501):
        if d>=30:
            assert capacity(d+15)-capacity(d+14)==capacity(d)-capacity(d-1)
            key=(d%15,states)
            if key in history:return {'earlier_depth':history[key],'later_depth':d,'peak_profiles':peak}
            history[key]=d
        inc=capacity(d)-capacity(d-1)
        assert inc in (0,1)
        assert all(reaches_end(digit(p,1,inc)) for p in states)
        states=hardest(digit(p,bit,inc) for p in states for bit in (0,1))
        peak=max(peak,len(states))
    raise AssertionError('no recurrent phase')


def main():
    found={'unmerged':replay(False),'merged':replay(True)}
    assert found['unmerged']=={'earlier_depth':356,'later_depth':386,'peak_profiles':93}
    assert found['merged']=={'earlier_depth':296,'later_depth':326,'peak_profiles':149}
    files=['audit_sloped_center_bridge.py','audit_first_bridge.py','BRIDGE_CENTER_DIFFERENCES.md','../algebra/SLOPED_BRIDGE.md']
    found.update(scope='independent recurrence for the 15/4 guarded center comparison',root_solved=False,
                 input_sha256={p:hashlib.sha256((HERE/p).read_bytes()).hexdigest() for p in files})
    (HERE/'sloped-center-bridge-audit.json').write_text(json.dumps(found,indent=2)+'\n')
    print(found['unmerged'],found['merged'])


if __name__=='__main__':main()
