read("perp_eisenstein_jobs.gp");
lattice(B,i)={
 if(i>#data,
     ct++;
     my(W=weights*B,U=qflll(W),L=B*U,WW=W*U,G=WW~*WW,ans=qfminim(G,R2,100000,2));
     if(ans[1]>200000,error("enumeration truncation"));
     my(MM=ans[3]);scanned+=matsize(MM)[2];
     for(j=1,matsize(MM)[2],
         my(v=L*MM[,j],X=v[1],Y=v[2],Z=v[3]);if(Z==0||gcd(v)!=1,next);
         if(bb*(X^3+Y^3)+3*(aa-bb)*X^2*Y-3*aa*X*Y^2==K*Z^3,
             if(Z<0,X=-X;Y=-Y;Z=-Z);
             print("SOLUTION ",[ki,d,idx,M,aa,bb,X,Y,Z]);sol++;
         );
     );
     return()
 );
 my(md=data[i][1]);
 foreach(data[i][2],v,
   my(w=v*B,h=1);while(gcd(w[h],md)>1,h++);
   my(inv=lift(Mod(w[h],md)^(-1)),T=matid(3));
   for(jj=1,3,if(jj==h,T[h,h]=md,T[h,jj]=(-w[jj]*inv)%md));
   lattice(B*T,i+1);
 );
};
run()={
 for(jj=1,#jobs,
     ki=jobs[jj][1];d=jobs[jj][2];idx=jobs[jj][3];M=jobs[jj][4];aa=jobs[jj][5];bb=jobs[jj][6];K=jobs[jj][7];data=jobs[jj][8];
     my(w=sqrtnint(M,6)+1);weights=matdiagonal([w,w,sqrtnint(K,3)+1]);
     my(det=prod(j=1,#data,data[j][1]));
     R2=(5*sqrtnint(det*matdet(weights),3))^2;ct=0;scanned=0;sol=0;
     lattice(matid(3),1);
     print("finished ",[ki,d,idx]," quadratic weights ",[weights[1,1],weights[2,2],weights[3,3]], " R2 ",R2," lattices ",ct," signed pairs ",scanned," primitive solutions ",sol);
 );
};
run()
