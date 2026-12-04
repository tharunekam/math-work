// Pilot for coefficient two at p=13. The 16 points are the verified generic basis.
p:=13; k:=GF(p); r:=k!2; lam:=k!2;
A<t,w>:=AffineSpace(k,2);
e:=1-lam*t;
h:=(t^7-r*e^7)*w^3-14*(t^5-r*e^5)*w^2+49*(t^3-r*e^3)*w-36*(t-r*e);
C:=Curve(A,h); assert Genus(C) eq 6;
bs:=[[0,1],[0,2],[1,-2],[1,-1],[1,1],[1,2],[1,3],[2,-3],
     [2,-2],[2,0],[2,1],[2,2],[2,3],[3,1],[3,2],[3,3]];
O:=C![r/(1+lam*r),0];
pts:=[C![(k!P[2])/(P[1]+lam*P[2]),(P[1]+lam*P[2])^2]:P in bs];
assert IsNonsingular(O) and &and[IsNonsingular(P):P in pts];
G,rep,cl:=ClassGroup(C);
iv:=Invariants(G); assert &*[v:v in iv|v ne 0] eq 22040966;
D0:=Divisor(O); v:=[Eltseq(cl(Divisor(P)-D0)):P in pts];
assert &and[&and[row[j] eq 0:j in [1..#iv]|iv[j] eq 0]:row in v];
print "INVARIANTS",iv;
for ell in [2,3,5,7] do
 sel:=[j:j in [1..#iv]|iv[j] ne 0 and IsDivisibleBy(iv[j],ell)];
 if #sel gt 0 then
  M:=Matrix(GF(ell),#v,#sel,&cat[[row[j]:j in sel]:row in v]);
  print "MOD",ell,"DIM",Rank(M),"ROWS",[Eltseq(M[i]):i in [1..Nrows(M)]];
  if ell eq 2 then
   prior:=Matrix(GF(2),16,1,[0,0,0,1,0,0,1,0,1,1,1,0,1,0,0,0]);
   print "JOINT TWO-DIMENSION",Rank(HorizontalJoin(prior,M));
  end if;
 end if;
end for;
