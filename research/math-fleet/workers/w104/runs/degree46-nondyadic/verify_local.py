"""Verify the binary specialization and all three Jacobians used for descent."""
import contextlib
import io
with contextlib.redirect_stdout(io.StringIO()):
    import replay as F
import split_fibres as S

assert len(S.poly(0,0))-1==114
E=S.poly(2,3)
assert len(E)-1==114 and S.ddf(E)=={1:4, 9:4, 37:2}
def first(x,v):
    return F.tmul(v,F.power(x,10))^F.tmul(v^1,F.power(x^1,10))
def h(x):
    return F.derivative(x,11)
out=[]
for x in F.inputs[::2]:
    v=x^(x>>23)
    out.append(F.tmul(first(x,v),first(v,x)) ^ F.tmul(h(x),h(v)))
assert out==[3293035,2799703,198706]
print("degree 114; F4 split degrees 1^4,9^4,37^2; Jacobians",*out)
