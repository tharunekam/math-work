B0=read("/tmp/w14_ninefield.bnf");B=bnfinit(B0.pol,1);pieces=read("/tmp/w14_perpnormpieces");read("perp_nine_final.gp");
F=517319*(x^3+1)+3*(197864-517319)*x^2-3*197864*x;R=polredbest(F,1);th=R[2];b0=517319;dd=12926015307133035361168673511566270948662138660751;MM=204410303641;kk=3*dd/MM;
ps=select(p->p!=3,Vec(factor(kk)[,1]));pp=vector(#ps,i,idealprimedec(B,ps[i]));J0=idealadd(B,b0,b0*th);J=idealmul(B,J0,idealprimedec(B,3)[1]);for(i=1,#ps,J=idealmul(B,J,pp[i][1]));
ids=concat(concat([J],concat(vector(#ps,i,vector(2,j,idealdiv(B,pp[i][j+1],pp[i][1]))))),[1,1,idealpow(B,B.gen[1],3),idealpow(B,B.gen[2],3)]);
cubeid(A,q)={my(FF=idealfactor(B,idealdiv(B,A,q)));if(vecmin(vector(matsize(FF)[1],i,(FF[i,2]%3)==0))!=1,error("ideals not cubes"));FF[,2]=FF[,2]/3;idealfactorback(B,FF)};
lic=vector(#pieces,i,cubeid(ids[i],pieces[i]));default(realprecision,3000);nf=nfnewprec(B.nf);co=vector(3,i,polcoef(lift(th),i-1));
form(id)={my(js=survivors[id][1],vs=survivors[id][2],ex=concat(concat([1],concat(vector(#ps,i,vector(2,j,js[i]==j)))),vs),bb=prod(i=1,#pieces,pieces[i]^ex[i]),ii=matid(3));for(i=1,#pieces,if(ex[i],ii=idealmul(B,ii,idealpow(B,lic[i],ex[i]))));my(normrat=nfeltnorm(B,bb)/(b0^2*kk),rt);if(!ispower(abs(normrat),3,&rt),error("invalid norm"));rt*=sign(normrat);my(ev=nfeltembed(nf,bb),sv=vector(3,i,abs(ev[i])^(1/3)),mat=matdiagonal(sv)*nf[5][1]*ii);my(U=qflll(round(10^1750*mat)));if(abs(matdet(U))!=1,error("not unimodular"));ii=ii*U;my(L=vector(3,i,nfbasistoalg(B,ii[,i])),cc=List());for(i=1,3,for(j=i,3,for(k=j,3,my(et=lift(bb*L[i]*L[j]*L[k]));listput(cc,(if(i==k,1,if(i==j||j==k,3,6)))*(co[2]*polcoef(et,2)-co[3]*polcoef(et,1))))));cc=Vec(cc);cc/=content(Pol(cc));print("FORM ",[id,vs,cc]);};
{for(k=1,#survivors,form(k));}
quit;
