from fractions import Fraction as Q
from itertools import combinations
import json
a=[Q(1,8),Q(2,8),Q(3,8)];A=sum(a);S=Q(1);u=[S-a[2]/2,(a[2]-a[0])/2,a[0]/2]
patterns=[1,2,4,6,5,3]
left=[sum(1<<(3+j)for j,col in enumerate(patterns)if col>>i&1)for i in range(3)]
directions=left+[7^col for col in patterns]
removed={(i,3+i,3+j)for i,j in combinations(range(3),2)}|{(i,6+i,6+j)for i,j in combinations(range(3),2)}|{(i,3+i,6+i)for i in range(3)}
faces=list(combinations(range(9),3))
def allowed(face):
 for i in face:
  if sum(directions[i]>>j&1 for j in face if j!=i)>1:return False
  if not any((directions[i]>>j&1)or(directions[j]>>i&1)for j in face if j!=i):return False
 return True
ordinary={f for f in faces if allowed(f)};assert removed<=ordinary and len(removed)==9
before=[q for q in combinations(range(9),4)if all(f in ordinary for f in combinations(q,3))]
after=[q for q in combinations(range(9),4)if all(f in ordinary-removed for f in combinations(q,3))]
assert len(before)==12 and not after
assert all(any(all(f in (ordinary-removed)|{hole}for f in combinations(q,3))for q in before)for hole in removed)
c=[3*((1-A+x)**2+(1-x)**2)for x in a]
assert c[1]-c[0]==-6*(a[1]-a[0])*a[2]and c[2]-c[1]==-6*(a[2]-a[1])*a[0]
def f(v):
 M=sum(a[i]*v[i]**2 for i in range(3))+2*sum(a[i]*v[i]*v[j]for i,j in combinations(range(3),2))
 return 3*A*max(1-S,0)**2+sum(c[i]*v[i]for i in range(3))+6*M
value=f(u);terms=(6*(a[1]-a[0]),6*(a[2]-a[1]))
def difference(x,y):
 v=[S-x-y,x,y]
 return f(v)-value-terms[0]*(x+y-a[2]/2)**2-terms[1]*(y-a[0]/2)**2
q00=difference(Q(0),Q(0));q10=difference(Q(1),Q(0));q01=difference(Q(0),Q(1))
q20=difference(Q(2),Q(0));q02=difference(Q(0),Q(2));q11=difference(Q(1),Q(1))
xx=(q20-2*q10+q00)/2;yy=(q02-2*q01+q00)/2
coefficients=[q00,q10-q00-xx,q01-q00-yy,xx,q11-q10-q01+q00,yy]
assert coefficients==[0]*6
print(json.dumps(dict(exact_difference_coefficients=list(map(str,coefficients)),left_masses=list(map(str,a)),right_patterns=patterns,fixed_right_total='2',fixed_left_outgoing_masses=['1']*3,unique_right_masses=list(map(str,u+u)),missing_faces=[list(f)for f in sorted(removed)],ordinary_allowed_faces=len(ordinary),ordinary_remaining_faces=len(ordinary-removed),squares=12,repaired_tetrahedra=0,missing_set_is_inclusion_minimal=True,minimum_value=str(value),square_coefficients=list(map(str,terms)),stationary_cumulative_masses=[str(a[2]/2),str(a[0]/2)]),indent=2))
