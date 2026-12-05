"""Encode the existing Strong fixed-five tree by child counts and verified fallback cutoffs.

The consumer rebuilds the sorted candidate list below the rough ceiling. On a
rank record it uses the first candidate after the retained children. An escape
stores the original quantized cutoff difference. This program checks the exact
cutoff inequality again and compares the complete list of children.
"""
from bisect import bisect_left
from hashlib import sha256
import json
from pathlib import Path
import sys
from run_five_strong import model, WindowModel
from quantized_cutoff_exact import round_cutoff

def read_varints(data):
    v = shift = 0
    for byte in data:
        v |= (byte & 127) << shift
        if byte < 128:
            yield v
            v = shift = 0
        else:
            shift += 7
    assert shift == 0

def main():
    tape, output = map(Path, sys.argv[1:])
    fixed = model(WindowModel)
    records = bytearray()
    used = 0
    def field(v, width):
        nonlocal used
        assert 0 <= v < 1 << width
        for j in range(width):
            if used % 8 == 0:
                records.append(0)
            records[-1] |= ((v >> j) & 1) << (used % 8)
            used += 1
    todo = [([5,23,137,547],3)]
    raw = tape.read_bytes()
    deltas = iter(read_varints(raw))
    escapes = count = 0
    digest = sha256()
    while todo:
        X,N = todo.pop()
        params = fixed.params(X)
        U,V = fixed.cutoff(X,params,N)
        assert U == N+next(deltas)
        children = fixed.live_children(N,U)
        ceiling = fixed.window_bounds[1] // 16
        broad = fixed.live_children(N,ceiling)
        k = len(children)
        assert broad[:k] == children
        trials = [max(5,N)] if k == 0 else []
        trials += [broad[k] if k < len(broad) else ceiling]
        accept = next((t for t in trials if fixed.sharp(X,params,t,16*t)),None)
        if accept is not None:
            assert fixed.live_children(N,accept) == children
            # Two modes for a zero-child state, with no extra bit for internal nodes.
            field(0,1)
            for _ in children: field(1,1)
            field(0,1)
            if k == 0: field(int(accept != max(5,N)),1)
        else:
            escapes += 1
            field(1,1)
            shift=max(0,(U-N).bit_length()-8)
            mantissa=(U-N)>>shift
            assert mantissa<<shift == U-N
            field(mantissa,8)
            field(shift,7)
        digest.update((json.dumps([N,X,U,V,children],separators=(',',':'))+'\n').encode())
        count += 1
        todo.extend(([p]+X,p+1) for p in reversed(children))
    assert next(deltas,None) is None
    output.write_bytes(records)
    result=dict(states=count,escapes=escapes,bits=used,bytes=len(records),
                original_trace_sha256=digest.hexdigest(),source_sha256=sha256(raw).hexdigest(),
                rank_tape_sha256=sha256(records).hexdigest(),kernel_verified=False)
    print(json.dumps(result,indent=2))
if __name__=='__main__':main()
