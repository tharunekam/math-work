"""Bind the row, graph distance and (9) bounds to the actual 512-place enclosures."""
from fractions import Fraction as Q
from pathlib import Path
import json
from verify import log_upper, ROWS

LANE = Path(__file__).resolve().parents[2]
cases = (
    # directory, Gaudron row, coordinate bound, inverse norm, MW norm bound,
    # rank, upper bound for sqrt(rank), reciprocal Gram bound, height A*T + log(C)+E
    ('ratio2-real-periods',0,Q(7,5),1,17,4,2,20,(3,600,7)),
    ('ratio32-real-periods',1,Q(9,10),2,30,5,Q(9,4),50,(3,1200,9)),
    ('remaining-real-periods/r4',2,64,64,11000,5,3,10**6,(3,5000,100)),
    ('remaining-real-periods/r6',3,64,64,11000,6,3,10**6,(3,5000,100)),
    ('remaining-real-periods/r12',4,64,64,11000,6,3,10**6,(3,5000,100)),
    *((f'length6-real-periods/{tag}',6,1000,1000,32000,3,2,10**6,(1000,1,1000))
      for tag in ('r2','r5over2','r5','r10')),
)


def check(case):
    directory,rowidx,absolute,inverse,mw_norm,rank,rank_root,recip_gram,height=case
    row = ROWS[rowidx]
    f = LANE/'c'/directory/'periods512.json'
    doc = json.loads(f.read_text())
    digits = doc['denominator_power_of_ten']
    den = 10**digits
    def matrix(key):
        data = []
        for entries in doc[key]:
            entries_upper = []
            for lower_str,upper_str in entries:
                l,h = int(lower_str),int(upper_str)
                assert 0 <= h-l <= 2
                entries_upper.append(Q(max(-l,h),den))
            data.append(entries_upper)
        return data
    period = matrix('real_period_columns')
    inv = matrix('inverse_real_period_matrix')
    metric = matrix('canonical_2theta_hermitian_matrix')
    vectors = matrix('two_point_logs_rows') + list(zip(*period))
    d = row.dimension
    assert len(vectors)==row.factors and all(len(v)==d for v in vectors)
    assert max(max(v) for v in vectors) < absolute
    assert max(map(sum,inv)) < inverse
    assert max(map(sum,metric)) < row.theta_metric_upper
    assert all(sum(v[i]*metric[i][j]*v[j] for i in range(d) for j in range(d))
               <row.max_norm_sq for v in vectors)
    # hhat(sum n_i G_i)=s^2 hhat(D_P); use the stated Gram bound.
    a,c,e=height
    assert recip_gram*max(a,log_upper(c)+e) <= mw_norm**2
    assert rank_root**2>=rank
    # Minimum x or squared center X where the small arc is used is 100.
    short=Q(2*max(row.direction_upper),100**d)
    # Divide by s*sqrt(1+T); both factors are >=1. The original row is bounded.
    period_row_factor=inverse*(short+absolute*(1+rank_root*mw_norm))
    assert max(mw_norm,1,period_row_factor)<row.row_scale
    return dict(data=directory, vectors=len(vectors), checked_decimals=digits,
                upper_mw_norm_factor=mw_norm, upper_coefficient_factor=row.row_scale)


if __name__=='__main__':
    print(json.dumps([check(case) for case in cases],indent=2))
