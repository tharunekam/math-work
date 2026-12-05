"""Check uniform preprocessing, exact finite prefix fibers and the integer loss transfer."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
from random import Random
import hashlib
import importlib.util
import json


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m);return m

def audit():
    folder=Path(__file__).resolve().parent
    def source(name,sub):
        local=folder/name
        return local if local.is_file() else folder.parent/sub
    hdr=load('header',source('header_model.py','tm2h1/machine.py'))
    prs=load('parser',source('parser_model.py','tm2h2/verify_parser.py'))
    rng=Random(401)
    def word(n,cs):
        return prs.enc(n)+prs.enc(len(cs))+[b for c in cs for b in prs.clause(c)]
    digest=hashlib.sha256();instances=0;tests=0
    for d in (3,4,5,6):
        # The returned machine closes over d, and takes only the encoded input.
        def crop(raw):
            header,_=hdr.operate(d,1,raw)
            short,_=prs.machine(header)
            return short
        for k in range(2,6):
            if d>2**k:continue
            for n in range(5):
                for _ in range(4):
                    cs=[[(rng.randrange(n),rng.randrange(2)) for j in range(3)] for i in range(2**k*n)]
                    actual=crop(word(n,cs));expected=word(n,cs[:d*n])
                    assert actual==expected
                    digest.update(bytes(actual));instances+=1
    # U(P) ≤ U(I); test all abstract failure counts, including all zero and rounded cases.
    for d in range(3,11):
        for k in range(d,13):
            for n in range(64):
                for total in range(n//k+1):
                    for missed in range(total+1):
                        assert d*missed<=n and Fraction(d*n-missed)>=Fraction(d*d-1,d*d)*(d*n)
                        tests+=1
    fiber_cases=0
    # Mark four small clause universes explicitly. An exhaustive projection
    # checks every fiber separately before testing several rejection events.
    for alphabet,short,long in [(2,3,8),(2,4,8),(3,2,5),(4,2,5)]:
        rows=Counter(w[:short] for w in product(range(alphabet),repeat=long))
        expect=alphabet**(long-short)
        assert len(rows)==alphabet**short and set(rows.values())=={expect}
        for cut in range(short*(alphabet-1)+2):
            nbad=sum(sum(x)>=cut for x in rows)
            assert sum(c for x,c in rows.items() if sum(x)>=cut)==nbad*expect
            fiber_cases+=1
    return {'valid_uniform_preprocessor_tests':instances,'integer_loss_transfer_tests':tests,
            'finite_fiber_events':fiber_cases,'output_stream_sha256':digest.hexdigest()}
if __name__=='__main__':print(json.dumps(audit(),sort_keys=True))
