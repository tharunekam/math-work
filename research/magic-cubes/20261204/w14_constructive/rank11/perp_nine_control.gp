B=read("/tmp/w14_ninefield.bnf");F=517319*(x^3+1)+3*(197864-517319)*x^2-3*197864*x;R=polredbest(F,1);th=R[2];b=517319;kk=subst(F,x,2);ga=3+th;bb=b*(2-th)/ga^3;rt=1/nfeltnorm(B,ga);if(nfeltnorm(B,bb)!=b^2*kk*rt^3,error("test norm"));
idc=idealhnf(B,ga);ev=nfeltembed(B,bb);sv=vector(3,i,abs(ev[i])^(1/3));W=idc*qflll(round(10^25*matdiagonal(sv)*B[7][5][1]*idc));L=vector(3,i,nfbasistoalg(B,W[,i]));vv=W^-1*nfalgtobasis(B,ga);if(denominator(vv)!=1||vecmax(abs(vv))>13,error("unsuitable control"));
co=vector(3,i,polcoef(lift(th),i-1));cc=List();
{for(i=1,3,for(j=i,3,for(k=j,3,my(et=lift(bb*L[i]*L[j]*L[k]));listput(cc,(if(i==k,1,if(i==j||j==k,3,6)))*(co[2]*polcoef(et,2)-co[3]*polcoef(et,1))))));}
cc=Vec(cc);cc/=content(Pol(cc));print("control cubic ",cc," expected coordinate ",Vec(vv));print1("SCAN 1 0");for(i=1,10,print1(" ",cc[i]%2^64));print();
etx=lift(bb*ga^3);la=polcoef(etx,2)/polcoef(lift(th),2);xx=(etx-la*lift(th))/b;yy=-la/b;zz=rt*nfeltnorm(B,ga);if([xx,yy,zz]!=[2,1,1],error("bad recovered control"));print("recovered binary point ",[xx,yy,zz]," right hand side ",kk);quit;
