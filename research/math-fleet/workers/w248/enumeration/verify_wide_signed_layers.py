"""Check signed histograms and reconstruct every retained small final signed layer."""
import json
import sys
from pathlib import Path

def check(row):
    n = row["n"]
    full, projected = row["layers"], row["quotient_layers"]
    translation, rotated = row["translation_counts"], row["rotated_translation_counts"]
    target, earlier = row["translation_parameter_distances"], row["rotated_parameter_distances"]
    expected = [2*a - translation[d] + (rotated[d-1] if d else 0)
                for d,a in enumerate(projected)] + [rotated[-1]]
    while expected and expected[-1] == 0:
        expected.pop()
    assert expected == full
    group_order, rem = n**3, n
    for p in range(2, n+1):
        if rem % p == 0:
            group_order = group_order//(p*p)*(p*p-1)
            while rem % p == 0:
                rem //= p
    assert sum(full) == group_order == row["size"] == 2*sum(projected)
    assert sum(projected) == row["quotient_size"]
    assert len(target) == len(earlier) == n
    assert [target.count(d) for d in range(len(projected))] == translation
    assert [earlier.count(d) for d in range(len(projected))] == rotated
    assert row["bitmap_bytes"] == 16*((sum(projected)+63)//64)
    first_fall = None
    violation = None
    for i,(a,b) in enumerate(zip(full,full[1:])):
        if a>b and first_fall is None:
            first_fall=i
        if a<b and first_fall is not None:
            violation=[first_fall,i]
            break
    assert violation == row["violation"]
    def neg(a):
        return tuple((-v)%n for v in a)
    classified = {}
    for d,h in enumerate(full):
        states=row["late_projective_matrices"].get(str(d))
        if states is None and d<len(projected):
            continue
        states=states or []
        assert len(states)==(projected[d] if d<len(projected) else 0)
        signed=set()
        for a,b,c,e in states:
            assert (a*e-b*c)%n==1
            if c==0 and a in (1,n-1):
                continue
            mat=(a,b,c,e)
            signed.update([mat,neg(mat)])
        for k in range(n):
            rotation_word=1+earlier[k]
            pure=min(k,n-k)
            assert target[k] == min(rotation_word,pure)
            mat=(1,k,0,1)
            if min(rotation_word,pure)==d:
                signed.add(mat)
            if rotation_word==d:
                signed.add(neg(mat))
        assert len(signed)==h,(n,d,len(signed),h)
        classified[d]=sorted(signed)
    assert len(full)-1 in classified or full[-1]>1024
    for cell in row["negative_unity_cells"]:
        d,s,t,ti=cell["saddle_rotation_T_Tinv"]
        assert (cell["u"]**2+1)%n==0 and s==d+1 and t==ti==d-1
    return {"n":n,"group_order":group_order,"peak":full.index(max(full)),
            "diameter":len(full)-1,"violation":violation,"complete_signed_late_layers":classified}

if __name__ == "__main__":
    data=json.loads(Path(sys.argv[1]).read_text())
    print(json.dumps(check(data),separators=(",",":")))
