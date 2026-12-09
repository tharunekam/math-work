"""Fraction-free all-parameter identity from Wästlund (41), at k=4.

The three displayed discrepancy arrays are numerical polynomial coefficients
from KSL/Machina Mathematica v2, Theorem 4.1, eqs. (3)-(5); the fourth
coefficient is eq. (6). No source code from that dossier is used.
All calculations below take place in the integral domain Z[m,n,z].
"""
from sympy.polys.rings import ring
from sympy import ZZ
from math import prod
import hashlib, json
R,m,n,z=ring('m,n,z',ZZ)
def mul(xs):return prod(xs,start=R.one)

tables={
 2:(2,[[-288,1032,-1500,1080,-372,48],[1032,-3680,5306,-3786,1294,-166],
 [-1500,5306,-7548,5303,-1788,227],[1080,-3786,5303,-3658,1213,-152],
 [-372,1294,-1788,1213,-396,49],[48,-166,227,-152,49,-6]]),
 3:(1,[[-288,672,-120,-600,408,-72],[672,-884,-2090,4130,-2182,354],
 [-120,-2090,7997,-9407,4267,-647],[-600,4130,-9407,9092,-3757,542],
 [408,-2182,4267,-3757,1469,-205],[-72,354,-647,542,-205,28]]),
 4:(1,[[288,480,-1560,960,-168],[480,-4312,6772,-3512,572],
 [-1560,6772,-8732,4172,-652],[960,-3512,4172,-1912,292],[-168,572,-652,292,-44]])}
def displayed():
  falling=mul((m-a)*(n-a) for a in range(4))
  d3=mul((m-a)*(n-b)-(3-a-b)*z for a in range(3) for b in range(3-a))
  gj={j:sum(c*m**(i+lo)*n**(k+lo) for i,row in enumerate(tab) for k,c in enumerate(row))
      for j,(lo,tab) in tables.items()}
  gj[5]=22*falling
  return falling*d3+sum(g*z**j for j,g in gj.items()),gj

def actual():
  """Two algebraically independent traversals of the triangular equations."""
  nodes=[(i,j) for i in range(1,5) for j in range(i+1)]
  diag={};rhs={};prefix={(0,0):R.one};num={(0,0):R.one};previous=R.one
  for i,j in nodes:
    v=i,j; h=n-4+i
    if j==i:
      diag[v]=h
      rhs[v]={(i,j-1):z,(i-1,j-1):h}
    else:
      diag[v]=(m-j)*h-(i-j)*z
      rhs[v]={(i-1,j):h}
      if j:
        rhs[v][i,j-1]=(i-j+1)*(m-j)*z
        rhs[v][i-1,j-1]=(m-j)*h
    num[v]=sum(b*previous.exquo(prefix[w])*num[w] for w,b in rhs[v].items())
    prefix[v]=previous*diag[v]
    previous=prefix[v]
  total=previous
  # Back substitution gives a direct exact linear-combination certificate.
  coeff={v:R.zero for v in [(0,0)]+nodes};coeff[(4,4)]=total;mult={}
  for v in reversed(nodes):
    mult[v]=coeff[v].exquo(diag[v])
    for w,b in rhs[v].items():coeff[w]+=b*mult[v]
  assert num[(4,4)]==coeff[(0,0)]
  H=mul(n-4+i for i in range(1,5))
  q=mul((m-a)*(n-b)-(4-a-b)*z for a in range(4) for b in range(4-a))
  assert total==H*q
  return num[(4,4)].exquo(H),mult,H,q

def sha(P):
  val=sorted([list(k)+[int(v)] for k,v in P.items()])
  return hashlib.sha256(json.dumps(val,separators=(',',':')).encode()).hexdigest()
if __name__=='__main__':
  actual_num,M,H,Q=actual()
  expected,gj=displayed()
  assert actual_num==expected
  delta=mul((m-a)*(n-b) for a in range(4) for b in range(4-a))
  assert Q.evaluate(z,0)==delta.evaluate(z,0)
  assert expected.evaluate(z,0)==delta.evaluate(z,0)
  out={'ring':'Z[m,n,z]','rank':4,'recurrence_equations':len(M),
    'comparison':'exact coefficient equality of the entire polynomial; no sample grid',
    'numerator_terms':len(actual_num),'numerator_sha256':sha(actual_num),
    'numerator_multidegree':list(map(int,actual_num.degrees())),
    'denominator_terms':len(Q),'denominator_sha256':sha(Q),
    'discrepancy_coefficients':[{'degree':j,'terms':len(g),'sha256':sha(g)} for j,g in gj.items()],
    'forward_and_backward_elimination_agree':True,'unproved_by_script':'zero-freeness, original matching integral identification, or Lean compilation'}
  print(json.dumps(out,indent=2))
