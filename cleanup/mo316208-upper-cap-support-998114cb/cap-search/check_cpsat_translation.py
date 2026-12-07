"""Compare the emitted CP-SAT protobuf with the reviewed all-map sparse inputs."""
import json
import numpy as np
from cpsat_search import MAP_FILE, build, exact_int, load_engine, row_limits, translate, validated_maps


def main():
    cp,_ = load_engine()
    maps = validated_maps(json.loads(MAP_FILE.read_bytes()))
    controls=[]
    for C,shift,sink,core in [(70,0,0,None),(90,4,0,0)]:
        src,_,_,info=build(C,shift,sink,maps,core)
        model,variables=translate(src,cp)
        proto=model.proto
        con=src["constraints"]
        m=con.A.tocsr()
        assert len(proto.variables)==len(variables)==m.shape[1]
        assert len(proto.constraints)==m.shape[0]
        assert not proto.has_objective() and not proto.has_floating_point_objective()
        for i,v in enumerate(proto.variables):
            assert list(v.domain)==[exact_int(src["bounds"].lb[i]),exact_int(src["bounds"].ub[i])]
        for r,out in enumerate(proto.constraints):
            assert out.has_linear()
            low,high=row_limits(con.lb[r],con.ub[r],cp)
            assert list(out.linear.domain)==[low,high]
            a,b=m.indptr[r:r+2]
            expected={int(j):exact_int(w) for j,w in zip(m.indices[a:b],m.data[a:b])}
            assert len(out.linear.vars)==len(expected)==len(out.linear.coeffs)
            assert dict(zip(out.linear.vars,out.linear.coeffs))==expected
        controls.append(dict(C=C,shift=shift,sink=sink,core_id=core,variables=m.shape[1],
                             rows=m.shape[0],verified_nonzero_coefficients=m.nnz))
    toy=[]
    for target in (1,2):
        model=cp.CpModel()
        x=model.new_int_var(0,1,"x")
        model.add_linear_constraint(x,target,target)
        solver=cp.CpSolver()
        solver.parameters.num_search_workers=1
        solver.parameters.random_seed=1
        solver.parameters.max_time_in_seconds=2
        status=solver.solve(model)
        assert status==(cp.OPTIMAL if target==1 else cp.INFEASIBLE)
        if target==1: assert solver.value(x)==1
        toy.append(solver.status_name(status))
    print(json.dumps(dict(status="pass",model_translation=controls,toy_solver_statuses=toy,
                          physical_cap_solves=0),sort_keys=True))


if __name__=="__main__": main()
