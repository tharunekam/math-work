print("PAIR15 DISCOVERY START ",getwalltime());
pair15bf=bnfinit(pairpoly,1);
print("PAIR15 PROVISIONAL ",[pair15bf.no,pair15bf.cyc,pair15bf.sign,pair15bf.disc]);
writebin("../root/ratio2-pair15-bnf.bin",pair15bf);
print("PAIR15 BNF SAVED ",getwalltime());
print("PAIR15 CLASS QUOTIENT CERTIFY START ",getwalltime());
pair15cert=bnfcertify(pair15bf,1);
if(pair15cert!=1,error("Class quotient was not certified"));
print("PAIR15 CLASS QUOTIENT CERTIFIED ",pair15cert," ",getwalltime());
pair15sp=concat(vector(#s0,j,idealprimedec(pair15bf,s0[j])));
pair15cyc=pair15bf.cyc;pair15gen=pair15bf.gen;
{
my(n=#pair15cyc,cols=List());
for(i=1,n,
  my(a=idealpow(pair15bf,pair15gen[i],pair15cyc[i]),z=bnfisprincipal(pair15bf,a,1));
  if(z[1]!=vector(n,j,0)~||idealhnf(pair15bf,z[2])!=idealhnf(pair15bf,a),error("Unverified class generator relation"));
  print("PAIR15 GENERATOR RELATION ",i," ",pair15cyc[i]," verified"));
for(i=1,#pair15sp,
  my(q=pair15sp[i],z=bnfisprincipal(pair15bf,q,1),a=idealhnf(pair15bf,1));
  for(j=1,n,a=idealmul(pair15bf,a,idealpow(pair15bf,pair15gen[j],z[1][j])));
  a=idealmul(pair15bf,a,idealhnf(pair15bf,z[2]));
  if(idealhnf(pair15bf,a)!=idealhnf(pair15bf,q),error("Unverified S-prime class expression"));
  listput(cols,z[1]);print("PAIR15 S RELATION ",[q.p,q.e,q.f,Vec(z[1])]," verified"));
my(rk=if(n,matrank(Mod(matconcat([matdiagonal(pair15cyc),Mat(Vec(cols))]),2)),0));
print("PAIR15 S CLASS QUOTIENT MOD2 RANK ",[rk,n]);
print("PAIR15 S CLASS ODD CERTIFIED ",rk==n);
print("PAIR15 SQUARECLASS DIMENSION IF ODD ",sum(i=1,2,pair15bf.sign[i])+#pair15sp);
}
print("PAIR15 COMPLETE ",getwalltime());
