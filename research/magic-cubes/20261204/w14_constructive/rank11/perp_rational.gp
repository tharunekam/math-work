read("perp_rational_jobs.gp");
lattice(B,i)={
 if(i>#data,
     ct++;
     my(W=weights*B,U=qflll(W),L=B*U,WW=W*U,G=WW~*WW,ans=qfminim(G,R2,100000,2));
     if(ans[1]>200000,error("enumeration truncation"));
     my(M=ans[3]);scanned+=matsize(M)[2];
     for(j=1,matsize(M)[2],
         my(v=L*M[,j],X=v[1],Y=v[2],Z=v[3]);if(!X*Y*Z||gcd(v)!=1,next);
         if(abc[1]*X^3+abc[2]*Y^3==abc[3]*Z^3,
             if(Z<0,X=-X;Y=-Y;Z=-Z);
             print("SOLVED DIAGONAL ",[ki,d,abc,X,Y,Z]);sol++;
         );
     );
     return()
 );
 my(m=data[i][1],j=data[i][2],k=data[i][3]);
 foreach(data[i][4],r,
   my(v=B[j,]-r*B[k,],h=1);
   while(gcd(v[h],m)>1,h++);
   my(inv=lift(Mod(v[h],m)^(-1)),T=matid(3));
   for(jj=1,3,if(jj==h,T[h,h]=m,T[h,jj]=(-v[jj]*inv)%m));
   lattice(B*T,i+1);
 );
};
run()={
 for(jobindex=1,#jobs,
     ki=jobs[jobindex][1];d=jobs[jobindex][2];abc=jobs[jobindex][3];data=jobs[jobindex][4];
     weights=matdiagonal(vector(3,j,sqrtnint(abc[j],3)+1));
     R2=(4*sqrtnint(d*matdet(weights),3))^2;ct=0;scanned=0;sol=0;
     lattice(matid(3),1);
     print("cover ",[ki,d,abc]," metric weights ",Vec(matdiagonal(weights)), " R2 ",R2," lattices ",ct," signed pairs tested ",scanned," primitive solutions ",sol);
 );
};
run()
