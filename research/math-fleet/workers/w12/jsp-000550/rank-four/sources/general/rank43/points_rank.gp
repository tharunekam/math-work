\\ Work on the explicit model over the original field variable x.
xxknown=vector(2,i,p43[i][1]);
nfpoly43=zz^3+E43.a2*zz^2+E43.a4*zz+E43.a6;
if(#nfroots(bn,nfpoly43),error("nonzero rational 2-torsion"));
print("rational 2-torsion = 0");
seen43=List();
{
forprime(pp=11,3000,if(pp!=181 && pp!=127 && pp!=107,
  my(ps=idealprimedec(bn,pp));
  for(k=1,#ps,if(ps[k].f==1 && !idealval(bn,E43.disc,ps[k]),
    my(modp=nfmodprinit(bn,ps[k]),vals=vector(2,i,nfmodpr(bn,xxknown[i],modp)),a2=nfmodpr(bn,E43.a2,modp),a4=nfmodpr(bn,E43.a4,modp),a6=nfmodpr(bn,E43.a6,modp));
    for(r=0,pp-1,if(r^3+a2*r^2+a4*r+a6==0 && vals[1]!=r && vals[2]!=r,
      my(bits=vector(2,i,!issquare(vals[i]-r)));if(bits!=[0,0] && !setsearch(Set(Vec(seen43)),bits),listput(seen43,bits);print("character ",[pp,k,r,bits]));if(#seen43==2,break(3))))))));
}
if(#seen43<2,error("rank certificate did not finish"),print("rank lower bound 2"));
