"""Certify all quartic coefficients, primitive normalization and a geometric height bound."""
import ast,itertools,json,math
from fractions import Fraction as F
from pathlib import Path
from dup_bound import main as dimension
HERE=Path(__file__).resolve().parent
def main():
    cert=dimension();assert cert['certified_exact_rank']==135
    cs=json.loads((HERE/'duplication.json').read_text())
    assert len(cs)==136 and all(isinstance(c,int)for c in cs)
    assert [cs[j*34+33] for j in range(4)]==[0,0,0,1]
    mon=list(itertools.combinations_with_replacement(range(4),4))
    # x_2^2*x_4^2 has coefficient one in the Kummer quartic.
    mon.remove((1,1,3,3))
    for line in (HERE/'dup_samples.txt').read_text().splitlines():
        u,v=ast.literal_eval(line.removeprefix('SAMPLE '))
        a=[math.prod(u[j]for j in e)for e in mon]
        du=[sum(c*z for c,z in zip(a,cs[j*34:(j+1)*34]))for j in range(4)]
        assert any(du) and all(du[i]*v[j]==du[j]*v[i]for i in range(4)for j in range(i))
    C=[sum(map(abs,cs[j*34:(j+1)*34]))for j in range(4)]
    # exp(21) > max(C), proved using its first 41 positive Taylor terms.
    assert sum(F(21**j,math.factorial(j))for j in range(41))>max(C)
    ds=[ast.literal_eval(s.removeprefix('ASYMPTOTIC POLE ')) for s in (HERE/'pole.txt').read_text().splitlines()]
    assert ds[-1]==[5,8635]
    # log2 <.694, proved by exp(.694)>2.
    assert sum(F(694,1000)**j/math.factorial(j) for j in range(11))>2
    assert (8635*F(694,1000)+7)/256<24
    return dict(coefficient_one_norms=C,general_upper_difference_for_alg_points=7,
                twice_pole_canonical_height_strictly_below=24)
if __name__=='__main__':print(json.dumps(main(),indent=2))
