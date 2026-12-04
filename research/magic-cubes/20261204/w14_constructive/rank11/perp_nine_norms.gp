B0=read("/tmp/w14_ninefield.bnf");B=bnfinit(B0.pol,1);
F=517319*(x^3+1)+3*(197864-517319)*x^2-3*197864*x;R=polredbest(F,1);th=R[2];bb=517319;dd=12926015307133035361168673511566270948662138660751;MM=204410303641;kk=3*dd/MM;
compact(V)={my(R=V);for(i=1,matsize(R)[1],R[i,2]=lift(Mod(R[i,2]+1,3))-1);nfbasistoalg(B,nffactorback(B,R))};
gen(Ideal)={my(s=bnfisprincipal(B,Ideal,7));if(s[1]!=[0,0]~,error("nontrivial ideal class ",s[1]));compact(s[2])};
ps=Vec(factor(kk)[,1]);ps=select(p->p!=3,ps);pp=vector(#ps,i,idealprimedec(B,ps[i]));J0=idealadd(B,bb,bb*th);J=idealmul(B,J0,idealprimedec(B,3)[1]);for(i=1,#ps,J=idealmul(B,J,pp[i][1]));
delta=gen(J);pieces=List();listput(pieces,delta);
{for(i=1,#ps,for(j=2,3,listput(pieces,gen(idealdiv(B,pp[i][j],pp[i][1])))));}
fu=bnfunits(B)[1];for(i=1,2,listput(pieces,compact(fu[i])));for(i=1,2,listput(pieces,gen(idealpow(B,B.gen[i],3))));pieces=Vec(pieces);print("number of explicit generators ",#pieces);
charp(z,p,P,mpr,g)={my(v=idealval(B,z,P),u=nfmodpr(B,z/p^v,mpr),c=u^((p-1)/3));if(c==1,0,if(c==g,1,2))};
{for(i=1,#ps,my(p=ps[i],mp=vector(3,j,nfmodprinit(B,pp[i][j])),g=Mod(2,p)^((p-1)/3),n=2);while(g==1,n++;g=Mod(n,p)^((p-1)/3));my(rt=vector(3,j,eval(Str(nfmodpr(B,th,mp[j])))),gg=vector(3,j,nfmodpr(B,n,mp[j])^((p-1)/3)));my(zd=vector(#pieces,k,vector(3,j,charp(pieces[k],p,pp[i][j],mp[j],gg[j]))));my(target=vector(3,j,my(m=j%3+1,n=(j+1)%3+1,rat=(rt[j]-rt[m])/(rt[j]-rt[n]),c=Mod(rat,p)^((p-1)/3));if(c==1,0,if(c==g,1,2))));print("CHAR ",[p,rt,target,zd]));}
write("/tmp/w14_perpnormpieces",pieces);quit;
