B=read("/tmp/w14_ninefield.bnf");J=read("/tmp/w14_perpnormpieces");F=517319*(x^3+1)+3*(197864-517319)*x^2-3*197864*x;R=polredbest(F,1);th=R[2];pr=idealprimedec(B,3)[1];pp=nfbasistoalg(B,pr[2]);print("uniformizer valuation ",idealval(B,pp,pr)," cubic residue modulus 7");
G=idealstar(B,idealpow(B,pr,7),2);ix=select(i->G.cyc[i]%3==0,vector(#G.cyc,i,i));
localcube(z)={my(v=idealval(B,z,pr),logv=ideallog(B,z/pp^v,G));concat([v%3],vector(#ix,i,logv[ix[i]]%3))};
print("LOCALS ",vector(#J,i,localcube(J[i])));
T=Set(concat(vector(27,i,if(i%3!=2,[],vector(9,j,localcube(517319*(3*j+1)*(i-th)))))));print("TARGETS ",T);quit;
