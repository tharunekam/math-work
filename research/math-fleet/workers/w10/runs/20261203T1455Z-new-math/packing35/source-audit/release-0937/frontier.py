from system_geometry import solve,problem
import sys
solver=sys.argv[1]
for k in ('C','F','G','J','K'):
    for mode in ('free','parity'):
        # A free rejection immediately implies a rejection of its fixed-cross subset.
        res=solve(k+'-twelve-'+mode,problem(k,mode),solver,100000)
        if res['status']=='UNSAT' or (res['status']=='SAT' and res.get('holes')==15):
            break
