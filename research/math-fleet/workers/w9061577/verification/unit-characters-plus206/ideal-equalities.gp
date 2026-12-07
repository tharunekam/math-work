F=-9335*x^4-232084*x^3+190896*x^2-137224*x-527636;L=9335;C=L^4/pollead(F);Q=C*subst(F,x,x/L);K=nfinit(Q);rrr=Mod(x,Q);J=idealhnf(K,L,rrr);allideals=ideallist(K,169,4);
w77VerifyTransport(hh,mat,ix)={my(idd=idealhnf(K,L*mat[1,1]-rrr*mat[2,1],L*mat[1,2]-rrr*mat[2,2]),target=idealmul(K,J,allideals[hh][ix]));if(idd!=target || idealnorm(K,idd)!=abs(C*hh),error("transported ideal mismatch"));print(["transport-verified",hh,mat,ix,idealnorm(K,idd),idd]);};
w77VerifyTransport(9,[3,-1;0,-1],1);
w77VerifyTransport(169,[4,1;-1,3],2);
