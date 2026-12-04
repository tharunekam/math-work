read("../../../general/ratio2/classes.gp");read("../../../general/ratio2/pair.gp");read("../../../general/ratio2/shared45.gp");
Mnf=nfinit(p45);K=pairnf;cubic=rsmall;Pk=pairpoly;z=Mod(x,cubic);w=z+abs45[3]*Mod(y,Pk);idmat=matid(45);
mu=vector(45,j,subst(lift(nfbasistoalg(Mnf,idmat[,j])),x,w));tr=matconcat(vector(45,j,Col(concat(vector(3,l,Vec(nfalgtobasis(K,polcoef(lift(mu[j]),l-1))))))));
bt=readvec("../projected-transfer/images.jsonl");qt=readvec("norm_square_roots.jsonl");
{for(j=1,#bt,my(c=tr*Col(bt[j]),a=Mod(sum(k=0,2,nfbasistoalg(K,c[15*k+1..15*k+15])*x^k),cubic),n=norm(a),b=nfbasistoalg(K,Col(qt[j])));if(n!=b^2,error("bad K norm at ",j)));print("RELATIVE NORM SQUARES ",#bt);}
