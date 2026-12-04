"""Replay both serialized invariants and test the LSBF machine with j prescribed."""

import hashlib
from itertools import product
import json
from pathlib import Path
import lowbits
import overlap


def serialized_check(rows, start, final, advance):
    assert any(s & start == s for s in rows[0])
    edges = 0
    for p in range(2):
        for s in rows[p]:
            assert not p or s & final
            for i,(k,d) in enumerate(lowbits.DIGITS):
                t = advance(s,i)
                assert any(u & t == u for u in rows[bool(p or d)])
                edges+=1
    return edges


def only_j_transition(k,d,j):
    table = []
    for ca, cb, old_borrow, x, y in lowbits.STATES:
        a=k+j+ca
        b=k+d+j+cb
        mask=0
        for xx,yy in product(range(1,5),repeat=2):
            if (lowbits.IMAGES[xx-1][a%2],lowbits.IMAGES[yy-1][b%2])==(x,y):
                mask |= 1 << lowbits.INDEX[a//2,b//2,int(d-j-old_borrow<0),xx,yy]
        table.append(mask)
    return table


if __name__ == "__main__":
    base=Path(__file__).resolve().parent
    data=json.loads((base/"lowbits-invariant.json").read_text())
    rows=[[int(s,16) for s in row] for row in data["invariant"]]
    low_edges=serialized_check(rows,lowbits.START,lowbits.END,lowbits.advance)
    assert low_edges==data["closure_edges"]
    data=json.loads((base/"raw-invariant.json").read_text())
    rows=[[int(s,16) for s in data["minimal_sets"][k]] for k in ("False","True")]
    start=1 << overlap.INDEX[0,0,False,1,1]
    start=overlap.advance(overlap.advance(start,0),0)
    high_edges=serialized_check(rows,start,overlap.FINAL,overlap.advance)
    assert high_edges==data["final_closure_checks"]

    tr={key:only_j_transition(*key) for key in product(range(2), repeat=3)}
    for kd,(k,d) in enumerate(lowbits.DIGITS):
        assert [x|y for x,y in zip(tr[k,d,0],tr[k,d,1])] == lowbits.TR[kd]
    word="1"
    for _ in range(7):
        word="".join({"1":"12","2":"23","3":"14","4":"32"}[x] for x in word)
    yes=no=0
    for k,d,j in product(range(32),repeat=3):
        state=lowbits.START
        for t in range(5):
            table=tr[(k>>t)&1,(d>>t)&1,(j>>t)&1]
            out=0
            while state:
                bit=state & -state
                out |= table[bit.bit_length()-1]
                state -= bit
            state=out
        expected = j<=d and word[k+j]!=word[k+d+j]
        assert expected == bool(state & lowbits.END)
        if expected: yes+=1
        else: no+=1
    sparse=json.loads((base/"small-spans-receipt.json").read_text())
    residue=json.loads((base/"residue-tables.json").read_text())
    result={"status":"PASS","lsbf_closure":low_edges,"msbf_closure":high_edges,
            "prescribed_j_digit_inputs":{"match_predicate_true":yes,"match_predicate_false":no},
            "max_exact_order_for_small_spans":24,"exact_nonzero_determinants":sparse["total_determinants"],
            "all_four_letters_at_length":residue["all_four_in_any_length"],
            "decoders":[[a["modulus"],a["radius"],a["size"],len(a["table"])]
                        for a in residue["decoders"]],
            "files_sha256":{p.name:hashlib.sha256(p.read_bytes()).hexdigest()
                            for p in sorted(base.iterdir()) if p.is_file()
                            and p.name not in {"audit-receipt.json","README.md"}}}
    (base/"audit-receipt.json").write_text(json.dumps(result,indent=2)+"\n")
    print(result)
