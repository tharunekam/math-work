"""Exact rational LP recovery for the fleet's 17-variable epsilon cover.

No files or network are used by exact_lp_recovery. Z3 proposes exact rational
models; Fraction independently replays every primal or dual condition.
The upper/lower row order matches high-alpha-coverage.py exactly.
"""
from fractions import Fraction as F
import ctypes as C
import ctypes.util
import hashlib
import json
import math
import time

EXACT_LP_TIMEOUT_MS = 15000

def _smt_q(q):
    q=F(q)
    z=str(abs(q.numerator)) if q.denominator==1 else "(/ %d %d)" % (abs(q.numerator),q.denominator)
    return "(- %s)" % z if q<0 else z

def _smt_linear(coefficients,names):
    terms=[]
    for q,name in zip(coefficients,names):
        q=F(q)
        if not q:continue
        terms.append(name if q==1 else "(- %s)"%name if q==-1 else "(* %s %s)"%(_smt_q(q),name))
    return "0" if not terms else terms[0] if len(terms)==1 else "(+ %s)"%" ".join(terms)

def _primitive_row(coefficients,bound):
    q=[F(x) for x in coefficients]+[F(bound)]
    den=math.lcm(*(v.denominator for v in q))
    z=[int(v*den) for v in q]
    g=0
    for v in z:g=math.gcd(g,abs(v))
    if not g:g=1
    return [F(v//g) for v in z[:-1]],F(z[-1]//g)

class _ExactLRA:
    def __init__(self,timeout_ms):
        self.lib=C.CDLL(C.util.find_library("z3") or "libz3.so.4")
        P=C.c_void_p;U=C.c_uint;S=C.c_char_p;B=C.c_bool
        signatures={
          "Z3_mk_config":(P,[]),
          "Z3_del_config":(None,[P]),
          "Z3_set_param_value":(None,[P,S,S]),
          "Z3_mk_context":(P,[P]),
          "Z3_del_context":(None,[P]),
          "Z3_mk_string_symbol":(P,[P,S]),
          "Z3_mk_real_sort":(P,[P]),
          "Z3_mk_const":(P,[P,P,P]),
          "Z3_mk_solver_for_logic":(P,[P,P]),
          "Z3_solver_inc_ref":(None,[P,P]),
          "Z3_solver_dec_ref":(None,[P,P]),
          "Z3_solver_from_string":(None,[P,P,S]),
          "Z3_solver_check":(C.c_int,[P,P]),
          "Z3_solver_get_reason_unknown":(S,[P,P]),
          "Z3_solver_get_model":(P,[P,P]),
          "Z3_model_inc_ref":(None,[P,P]),
          "Z3_model_dec_ref":(None,[P,P]),
          "Z3_model_eval":(B,[P,P,P,B,C.POINTER(P)]),
          "Z3_get_numeral_string":(S,[P,P]),
          "Z3_mk_params":(P,[P]),
          "Z3_params_inc_ref":(None,[P,P]),
          "Z3_params_dec_ref":(None,[P,P]),
          "Z3_params_set_uint":(None,[P,P,P,U]),
          "Z3_solver_set_params":(None,[P,P,P]),
          "Z3_get_error_msg":(S,[P,U]),
          "Z3_get_full_version":(S,[])
        }
        for name,(result,args) in signatures.items():
            fn=getattr(self.lib,name);fn.restype=result;fn.argtypes=args
        self.errors=[]
        self._error_type=C.CFUNCTYPE(None,P,U)
        self.lib.Z3_set_error_handler.restype=None
        self.lib.Z3_set_error_handler.argtypes=[P,self._error_type]
        cfg=self.lib.Z3_mk_config()
        self.lib.Z3_set_param_value(cfg,b"model",b"true")
        self.ctx=self.lib.Z3_mk_context(cfg)
        self.lib.Z3_del_config(cfg)
        if not self.ctx:raise RuntimeError("Z3 context construction failed")
        def handler(ctx,code):
            msg=self.lib.Z3_get_error_msg(ctx,code)
            self.errors.append(msg.decode() if msg else "Z3 error %s"%code)
        self._handler=self._error_type(handler)
        self.lib.Z3_set_error_handler(self.ctx,self._handler)
        self.timeout_ms=int(timeout_ms)
        self.version=self.lib.Z3_get_full_version().decode()
    def close(self):
        if self.ctx:self.lib.Z3_del_context(self.ctx);self.ctx=None
    def query(self,body,names):
        ctx=self.ctx;L=self.lib;self.errors=[]
        solver=L.Z3_mk_solver_for_logic(ctx,L.Z3_mk_string_symbol(ctx,b"QF_LRA"))
        if not solver:raise RuntimeError("Z3 QF_LRA solver construction failed")
        L.Z3_solver_inc_ref(ctx,solver)
        params=L.Z3_mk_params(ctx);L.Z3_params_inc_ref(ctx,params)
        L.Z3_params_set_uint(ctx,params,L.Z3_mk_string_symbol(ctx,b"timeout"),self.timeout_ms)
        L.Z3_solver_set_params(ctx,solver,params);L.Z3_params_dec_ref(ctx,params)
        script="\n".join(["(declare-fun %s () Real)"%name for name in names]+body)
        started=time.monotonic()
        try:
            L.Z3_solver_from_string(ctx,solver,script.encode())
            if self.errors:raise RuntimeError("; ".join(self.errors))
            status=L.Z3_solver_check(ctx,solver)
            if self.errors:raise RuntimeError("; ".join(self.errors))
            info={"status":{1:"sat",-1:"unsat",0:"unknown"}.get(status,"invalid"),
                  "elapsed_seconds":round(time.monotonic()-started,6),
                  "query_sha256":hashlib.sha256(script.encode()).hexdigest(),
                  "timeout_ms":self.timeout_ms}
            if status==0:
                info["reason"]=L.Z3_solver_get_reason_unknown(ctx,solver).decode()
                return None,info
            if status==-1:return None,info
            if status!=1:raise RuntimeError("unexpected Z3 status")
            model=L.Z3_solver_get_model(ctx,solver)
            if not model:raise RuntimeError("sat without model")
            L.Z3_model_inc_ref(ctx,model)
            try:
                real=L.Z3_mk_real_sort(ctx);values=[]
                for name in names:
                    var=L.Z3_mk_const(ctx,L.Z3_mk_string_symbol(ctx,name.encode()),real)
                    value=C.c_void_p()
                    if not L.Z3_model_eval(ctx,model,var,True,C.byref(value)):
                        raise RuntimeError("model evaluation failed for "+name)
                    txt=L.Z3_get_numeral_string(ctx,value)
                    if not txt:raise RuntimeError("non-rational model entry for "+name)
                    values.append(F(txt.decode()))
                if self.errors:raise RuntimeError("; ".join(self.errors))
                return values,info
            finally:L.Z3_model_dec_ref(ctx,model)
        finally:L.Z3_solver_dec_ref(ctx,solver)

def exact_lp_recovery(selected,eq):
    """Return (Fraction model, info, None) or (None, info, exact certificate).

    selected/eq are sequences of (17 rational coefficients, rational RHS).
    A returned certificate uses the original unscaled row dictionary:
    selected, upper_i, lower_i for i=0..16; equalities separately.
    Neither an unknown solver answer nor an unverified float becomes evidence.
    """
    begin=time.monotonic()
    rows=[([F(x) for x in a],F(b)) for a,b in selected]
    equalities=[([F(x) for x in a],F(b)) for a,b in eq]
    if any(len(a)!=17 for a,b in rows+equalities):
        raise ValueError("exact_lp_recovery requires dimension17")
    upper=[F(1,5)]*16+[F(1,20)]
    allrows=rows[:]
    for i,u in enumerate(upper):
        allrows.append(([F(int(j==i)) for j in range(17)],u))
        allrows.append(([F(-int(j==i)) for j in range(17)],F(0)))
    info={"lp_status":4,"message":"exact QF_LRA recovery","objective":None,
          "recovery_backend":"ctypes libz3 QF_LRA","queries":[]}
    solver=_ExactLRA(EXACT_LP_TIMEOUT_MS);info["z3_version"]=solver.version
    def dot(a,b):return sum((x*y for x,y in zip(a,b)),F(0))
    def primal_ok(x):
        return len(x)==17 and x[16]>0 and all(0<=v<=u for v,u in zip(x,upper)) and all(dot(a,x)<=b for a,b in rows) and all(dot(a,x)==b for a,b in equalities)
    def cert_from_values(values,target,kind):
        nr=len(allrows);lam=values[:nr];mu=values[nr:]
        if len(lam)!=nr or len(mu)!=len(equalities) or any(x<0 for x in lam):
            raise RuntimeError("dual nonnegativity/dimension replay failed")
        combined=[sum((lam[i]*allrows[i][0][j] for i in range(nr)),F(0))+
                  sum((mu[i]*equalities[i][0][j] for i in range(len(mu))),F(0)) for j in range(17)]
        rhs=sum((lam[i]*allrows[i][1] for i in range(nr)),F(0))+sum((mu[i]*equalities[i][1] for i in range(len(mu))),F(0))
        if combined!=target or (rhs!=-1 if kind=="closure_contradiction" else rhs>0):
            raise RuntimeError("exact Fraction dual replay failed")
        return {"kind":kind,
                "inequality_multipliers":[[i,str(x)] for i,x in enumerate(lam) if x],
                "equality_multipliers":[[i,str(x)] for i,x in enumerate(mu) if x],
                "result_coefficients":list(map(str,combined)),
                "result_bound":str(rhs),
                "row_layout":"selected rows, then upper_i, lower_i for i=0..16; equalities separately",
                "verified_exact":True}
    try:
        names=["x%d"%i for i in range(17)]
        body=[]
        for a,b in allrows:
            aa,bb=_primitive_row(a,b)
            body.append("(assert (<= %s %s))"%(_smt_linear(aa,names),_smt_q(bb)))
        for a,b in equalities:
            aa,bb=_primitive_row(a,b)
            body.append("(assert (= %s %s))"%(_smt_linear(aa,names),_smt_q(bb)))
        x,q=solver.query(body+["(assert (> x16 0))"],names)
        q["purpose"]="strict_primal";info["queries"].append(q)
        if x is not None:
            if not primal_ok(x):raise RuntimeError("exact Fraction primal replay failed")
            info.update(lp_status=0,message="exact rational feasible model; no optimality claim",
                        objective=-float(x[16]),exact_margin=str(x[16]),verified_exact=True,
                        elapsed_seconds=round(time.monotonic()-begin,6))
            return x,info,None
        # Distinguish an infeasible closed system from a zero-margin feasible one.
        closed,q=solver.query(body,names)
        q["purpose"]="closed_primal";info["queries"].append(q)
        if closed is not None:
            if not (all(dot(a,closed)<=b for a,b in allrows) and all(dot(a,closed)==b for a,b in equalities)):
                raise RuntimeError("closed primal replay failed")
            if closed[16]>0:
                if not primal_ok(closed):raise RuntimeError("closed model unexpectedly invalid")
                info.update(lp_status=0,message="exact rational feasible model from closure; no optimality claim",
                            objective=-float(closed[16]),exact_margin=str(closed[16]),verified_exact=True,
                            elapsed_seconds=round(time.monotonic()-begin,6))
                return closed,info,None
        preferred=["closure_contradiction","strict_margin_nonpositive"] if q["status"]=="unsat" else ["strict_margin_nonpositive","closure_contradiction"]
        nr=len(allrows);dn=["l%d"%i for i in range(nr)]+["m%d"%i for i in range(len(equalities))]
        for kind in preferred:
            target=[F(0)]*17
            if kind=="strict_margin_nonpositive":target[16]=F(1)
            dual=["(assert (>= l%d 0))"%i for i in range(nr)]
            for j in range(17):
                co=[a[j] for a,b in allrows]+[a[j] for a,b in equalities]
                aa,bb=_primitive_row(co,target[j])
                dual.append("(assert (= %s %s))"%(_smt_linear(aa,dn),_smt_q(bb)))
            co=[b for a,b in allrows]+[b for a,b in equalities]
            aa,bb=_primitive_row(co,F(-1) if kind=="closure_contradiction" else F(0))
            dual.append("(assert (%s %s %s))"%("=" if kind=="closure_contradiction" else "<=",_smt_linear(aa,dn),_smt_q(bb)))
            values,dq=solver.query(dual,dn)
            dq["purpose"]="dual_"+kind;info["queries"].append(dq)
            if values is None:continue
            cert=cert_from_values(values,target,kind)
            info.update(lp_status=2 if kind=="closure_contradiction" else 0,
                        message="exact rational Farkas certificate independently replayed",
                        objective=None if kind=="closure_contradiction" else 0.0,
                        exact_certificate_kind=kind,verified_exact=True,
                        elapsed_seconds=round(time.monotonic()-begin,6))
            return None,info,cert
        info.update(message="exact recovery inconclusive; no model or certificate claimed",
                    elapsed_seconds=round(time.monotonic()-begin,6))
        return None,info,None
    finally:solver.close()
