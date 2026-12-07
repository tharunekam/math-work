"""Check the open scalar room used when approximating the endpoint in cut norm."""
from fractions import Fraction as F
import json
limit = F(101,100000000)
density_error = F(1001,100)
alpha_error = F(20,3)
low_degree = F(751,2000)
rho_min = F(2,5)-density_error*limit
m = 700*limit
assert 2*F(2,5)*density_error-8-density_error**2*limit>0
assert 700*(rho_min-low_degree)>density_error+alpha_error
assert (low_degree-m)/(1-m)>F(3,8)
pmin,pmax = F(1,5)-720*limit,F(1,5)+720*limit
rmin,rmax = F(1,2)-2*pmax,F(1,2)-2*pmin
assert rmin/pmax>F(49,100) and rmax/pmin<1
print(json.dumps({'enlarged_epsilon':str(limit),'core_degree_lower':str((low_degree-m)/(1-m)),
 'half_ratio_lower':str(rmin/pmax),'half_ratio_upper':str(rmax/pmin),
 'support_label_patterns':2**6-1,'missing_weight_factor_bound':str(F(21500,49))},indent=2))
