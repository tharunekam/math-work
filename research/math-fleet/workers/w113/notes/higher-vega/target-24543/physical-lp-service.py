import sys
import json
import numpy as np
from scipy.optimize import linprog

for s in sys.stdin.buffer:
    try:
        a, b, c = json.loads(s)
        r = linprog(-np.array(c),A_ub=a,b_ub=b,method='highs-ds',
                    options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
        obj = {'s':0,'val':-r.fun,'x':r.x.tolist(),'dual':(-r.ineqlin.marginals).tolist()} if r.success else {'s':r.status}
    except Exception as e:
        obj={'error':str(e)}
    print(json.dumps(obj,separators=(',',':')),flush=True)
