"""Exact algebra and exponent checks for the stage and common-window proofs.

Run: python3 check_stage_common_window.py
These checks corroborate the symbolic reductions and rational exponent margins.
They do not supply the analytic estimates or a numerical threshold constant.
"""
from fractions import Fraction as Q
import json
import sympy as s

j,d,m,k,b,u,x,L,O,T,Y,P=s.symbols("j d m k b u x L O T Y P")
g=j*x/(1-j/m)
gamma=(1-x)/(j*x)-1/(m*x)
G=(1-d/j)*g/d
checks={}
def zero(name, expression):
    assert s.cancel(s.expand(expression)) == 0, name
    checks[name]=True

zero("gamma_regularization",g*(gamma+1/j)-1)
zero("higher_degree_regular_difference",
     (g/d)*(gamma*d*L+d*O/j+L-O-P)-((1+G)*L-G*O-g*P/d))
zero("degree_one_source",g/x-j/(1-j/m))
delta_source=j/(1-j/m)-(j-1)/(1-(j-1)/m)
zero("first_source_difference",delta_source-1/((1-j/m)*(1-(j-1)/m)))
physical_g=g.subs(x,1-(b+k)*j*u/(k*(b+j)))
physical_G=(1-d/j)*physical_g/d
p=(j-d)*b*(k-j)/(d*k*(b+j)*(1-j/m))
t=(j-d)*(b+k)*j/(d*k*(b+j)*(1-j/m))
zero("real_drift_decomposition",physical_G-p-t*(1-u))
Pexpr=-Y*T+(1+Y)*(s.exp(-T)-1+T)
X=(1+Y)*s.exp(-T)-1
assert s.simplify(X-Y+T-Pexpr)==0
checks["nonlinear_source_identity"]=True

# The finite geometric identity uses the composed operator A=G*Delta.
# G and Delta need not commute.
a,c,e,f=s.symbols("a c e f")
Gmat=s.diag(a,c)
Delta=s.Matrix([[1,-1],[e,f]])
Amat=Gmat*Delta
assert Gmat*Delta != Delta*Gmat
for N in (1,2,3,4):
    S=s.zeros(2)
    for h in range(N):
        S+=(-Amat)**h
    error=(s.eye(2)+Amat)*S-s.eye(2)+(-Amat)**N
    assert all(s.expand(z)==0 for z in error)
checks["noncommuting_finite_neumann_orders_1_through_4"]=True

margins={}
def positive(name, left, right):
    gap=left-right
    assert gap>0,name
    margins[name]=str(gap)

positive("stage_outer_power",Q(149,100),Q(4,3)+Q(7,48))
assert Q(9,16)-Q(7,8)+Q(1,50)+Q(1,16)==-Q(23,100)
assert 1-Q(7,8)+Q(1,50)+Q(1,16)==Q(83,400)
positive("stage_operator_absorbs_constants",Q(23,100),Q(1,5))
positive("stage_degree_one_base",Q(21,100),Q(83,400))
positive("stage_residual_below_N",Q(1,16),Q(3,50))
positive("stage_residual_beats_degree_loss",Q(3,50),2*Q(1,50))
positive("stage_forgetting_beats_residual",Q(17,200),Q(3,50))
assert min(Q(7,8)-Q(1,50)-Q(9,16),Q(7,8)-Q(1,50),
           Q(98,100)-Q(1,50)-Q(7,8))==Q(17,200)
positive("stage_early_majorant",Q(9,20),Q(7,16))
positive("stage_late_majorant",Q(9,20),2*Q(21,100))
assert (1-Q(1,50))/2==Q(49,100)

positive("common_outer_power",Q(29,20),Q(4,3)+Q(17,150))
positive("common_total_domain_budget",Q(39,50),Q(67,100)+Q(21,200))
positive("common_minimum_strip_grows",Q(67,100),Q(1,10))
positive("common_operator_absorbs_constants",Q(67,100)-Q(33,50),Q(1,200))
positive("common_stage_separation",Q(39,50),Q(33,50))
positive("common_residual_below_N",Q(21,200),Q(103,1000))
positive("common_residual_beats_weight_loss",Q(103,1000),Q(1,10))
assert min(Q(39,50)-Q(33,50),Q(39,50),2*Q(9,20)-Q(39,50))==Q(3,25)
positive("common_forgetting_beats_weight_loss",Q(3,25),Q(1,10))
positive("common_final_error_exponent",Q(103,1000),Q(101,1000))
positive("common_error_beats_unweighting",Q(101,1000),Q(1,10))
positive("common_early_majorant",Q(2,5),Q(39,100))
assert (1-Q(1,10))/2==Q(9,20)
positive("common_tail_dominates_early",Q(9,20),Q(2,5))

print(json.dumps({"symbolic_checks":checks,"strict_exponent_margins":margins},indent=2))
