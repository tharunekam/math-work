"""Screen every archived candidate vector plane on either of the two conditional long supports."""
import argparse
from base64 import b64decode
from collections import Counter
import ctypes
from hashlib import sha256
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
from short_census import CHECKER_SHA256, classify


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checker', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    catalog = HERE / 'conditional-423-vector-models.json'
    assert sha256(catalog.read_bytes()).hexdigest() == '15b8f64816e7e5a0d4032f1c163c965d622ed2704652336df9d927014e2a6f1d'
    archive = json.loads(catalog.read_bytes())
    assert sha256(args.checker.read_bytes()).hexdigest() == CHECKER_SHA256
    lib = ctypes.CDLL(str(args.checker.resolve()))
    lib.check_partial.argtypes = [ctypes.POINTER(ctypes.c_short), ctypes.POINTER(ctypes.c_int)]
    lib.check_partial.restype = ctypes.c_int
    spec = spec_from_file_location('geometry', HERE / 'verify-nonvector-fragments.py')
    g = module_from_spec(spec)
    spec.loader.exec_module(g)
    root = json.loads((HERE / 'direct-census.json').read_bytes())
    D = g.relations.geometry(root['sample_record'])
    for d,t in archive['assumed_lines']:
        for arm in g.relations.differences([0,d,g.sub(t,d)]):
            assert D.setdefault(arm,t) == t
    def span(vectors):
        H = {0}
        for v in vectors:
            H = {g.add(q,r) for q in H for r in (0,v,g.neg[v])}
        return sorted(H)
    for coll in archive['collections']:
        d,t = coll['line']
        total = Counter()
        for support in coll['supports']:
            v = support['v']
            raw = b64decode(support['models'], validate=True)
            assert len(raw) == 13*support['count']
            target = args.output / f'{d}-{v}.json'
            if target.exists():
                seen = json.loads(target.read_bytes())
                assert seen['models_sha256'] == sha256(raw).hexdigest()
                total.update(r['status'] for r in seen['cases'])
                continue
            H = span([d,t,v])
            axes = [x for x in H if 0 < x < g.neg[x]]
            assert len(H)==27 and len(axes)==13
            cases = []
            for n in range(support['count']):
                local = dict(D)
                for a,i in zip(axes,raw[13*n:13*n+13]):
                    val = H[i]
                    assert local.setdefault(a,val)==val and local.setdefault(g.neg[a],val)==val
                buf = (ctypes.c_short*2187)(*(local.get(x,-1) for x in range(2187)))
                witness = (ctypes.c_int*3)()
                status = lib.check_partial(buf,witness)
                assert status in (0,1,2)
                case = {'id':n,'status':status}
                if status:
                    case['proof'] = classify(local,witness,status)
                cases.append(case)
                total[status] += 1
            rec = {'line':coll['line'],'v':v,'models_sha256':sha256(raw).hexdigest(),'cases':cases}
            tmp = target.with_suffix('.tmp')
            tmp.write_text(json.dumps(rec,separators=(',',':'))+'\n')
            tmp.replace(target)
            print(d,v,len(cases),'cumulative',dict(total),flush=True)
        assert sum(total.values()) == coll['n']


if __name__=='__main__':
    main()
