"""Check the ordinary one-program construction against exact indexed grouping."""
from hashlib import sha256
from itertools import product
import json
from random import Random
from block_machine import enc_nat, lift_test, read_nat


def clause_bytes(lits):
    return tuple(b for v, s in lits for b in ((s,) + enc_nat(v)))


def encode(n, clauses):
    return enc_nat(n) + enc_nat(len(clauses)) + tuple(b for c in clauses for b in c)


def main():
    rng = Random(20261205)
    digest = sha256()
    counts = {'valid': 0, 'malformed': 0, 'individual_test_calls': 0}
    def verify(n, d, clauses, f):
        seen = []
        word = encode(n,clauses)
        size = n*d
        blocks = [] if not size else [encode(n,clauses[i:i+size]) for i in range(0,len(clauses)-size+1,size)]
        def logged(x):
            seen.append(x)
            return f(x)
        got=lift_test(d,logged,word)
        assert seen==blocks
        expected=bool(blocks) and 2*sum(map(f,blocks))>=len(blocks)
        assert got==expected
        counts['valid']+=1
        counts['individual_test_calls']+=len(blocks)
        digest.update(bytes(word)+bytes((d,got)))
    # One variable gives exactly eight signed clauses. Enumerate all three-clause arrays.
    alphabet=[clause_bytes(tuple((0,sign) for sign in signs)) for signs in product((False,True),repeat=3)]
    for m in range(4):
        for cs in product(alphabet,repeat=m):
            for d in (1,2,3,4):
                verify(1,d,cs,lambda x: x.count(True)%2 == 0)
    verify(0,3,[],lambda _:True)
    for _ in range(1800):
        n=rng.randrange(1,9);d=rng.randrange(1,8);m=rng.randrange(0, min(90,9*n*d)+1)
        clauses=[clause_bytes(tuple((rng.randrange(n),bool(rng.getrandbits(1))) for _ in range(3))) for _ in range(m)]
        verify(n,d,clauses,lambda x:sha256(bytes(x)).digest()[0]>=128)
    calls=[]
    for bad in [(True,)*n for n in range(50)] + [(False,True),(True,False,False,False),
                enc_nat(1)+enc_nat(2**2048),enc_nat(1)+enc_nat(1)+clause_bytes(((1,True),)*3),
                encode(1,[alphabet[0]])+(False,)]:
        assert not lift_test(1,lambda x:calls.append(x) or True,bad)
        counts['malformed']+=1
    assert not calls
    for n in list(range(4096))+[2**4096-1]:
        assert read_nat(enc_nat(n),0)==(n,len(enc_nat(n)))
    print(json.dumps({**counts,'rows_sha256':digest.hexdigest()},indent=2))
if __name__=='__main__':
    main()
