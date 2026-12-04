"""Check the common numerical analytic hypotheses on the actual two-real-root curves."""
from fractions import Fraction as F
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
def verify(r):
    d=json.loads((HERE.parents[1]/f"c/remaining-real-periods/r{r}/periods512.json").read_text())
    den=10**d["denominator_power_of_ten"]
    def sup(cell):
        lo,hi=map(int,cell)
        assert 0 <= hi-lo <= 2
        return F(max(abs(lo),abs(hi)),den)
    M=[[sup(a) for a in row] for row in d["canonical_2theta_hermitian_matrix"]]
    J=[[sup(a) for a in row] for row in d["inverse_real_period_matrix"]]
    U=d["two_point_logs_rows"]+list(zip(*d["real_period_columns"]))
    assert len(U)==(8 if r==4 else 9)
    sinv=max(map(sum,J))
    rho=max(map(sum,M))
    logs=max(sup(a) for row in U for a in row)
    norm2=max(sum(sup(u[i])*M[i][j]*sup(u[j]) for i in range(2) for j in range(2)) for u in U)
    assert sinv<64 and rho<2**16 and logs<64 and norm2<2**20
    def ceiling(q):
        return -(-q.numerator//q.denominator)
    return {"metric_spectral_norm_upper_integer":ceiling(rho),"inverse_period_linf_upper_integer":ceiling(sinv),
         "coordinate_abs_upper_integer":ceiling(logs),"real_vector_2theta_squared_norm_upper_integer":ceiling(norm2)}
if __name__=="__main__":
    print(json.dumps({r:verify(r) for r in (4,6,12)},indent=2))
