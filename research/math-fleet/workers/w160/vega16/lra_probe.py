"""Query the installed Z3 C API about finite unions of rational polyhedra."""
from ctypes import CDLL,CFUNCTYPE,c_uint,c_char_p,c_void_p
from fractions import Fraction
import re

lib=CDLL('libz3.so.4')
for name,restype,argtypes in [
 ('Z3_mk_config',c_void_p,[]),('Z3_mk_context',c_void_p,[c_void_p]),
 ('Z3_del_context',None,[c_void_p]),('Z3_del_config',None,[c_void_p]),
 ('Z3_eval_smtlib2_string',c_char_p,[c_void_p,c_char_p])]:
    fn=getattr(lib,name);fn.restype=restype;fn.argtypes=argtypes

def evaluate(code):
    cfg=lib.Z3_mk_config()
    ctx=lib.Z3_mk_context(cfg)
    hook_type=CFUNCTYPE(None,c_void_p,c_uint)
    hook=hook_type(lambda ctx,err:None)
    lib.Z3_set_error_handler.argtypes=[c_void_p,hook_type]
    lib.Z3_set_error_handler(ctx,hook)
    try:
        return lib.Z3_eval_smtlib2_string(ctx,code.encode()).decode()
    finally:
        lib.Z3_del_context(ctx);lib.Z3_del_config(cfg)

def decimal(v):
    if isinstance(v,list):
        op,*args=v
        if op=='/':return decimal(args[0])/decimal(args[1])
        if op=='-':return -decimal(args[0])
        raise ValueError(v)
    return Fraction(v)

def sexp(s):
    stack=[[]]
    for t in re.findall(r'\(|\)|[^()\s]+',s):
        if t=='(':stack.append([])
        elif t==')':a=stack.pop();stack[-1].append(a)
        else:stack[-1].append(t)
    if len(stack)!=1:raise ValueError(s)
    return stack[0]

if __name__=='__main__':
    print(evaluate('(declare-const x Real)(assert (= (* 3 x) 1))(check-sat)(get-value (x))'))
