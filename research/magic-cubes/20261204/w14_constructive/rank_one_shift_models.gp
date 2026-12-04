Q=22611991922;E=ellinit([0,0,0,0,-432*Q^2]);
C=ell2cover(E);
{for(j=1,#C,my(m,n,v=C[j][1],M=hyperellminimalmodel(v,&m),R=hyperellred(M,&n),h=hyperellratpoints(R,500000,1));
 print("new twist quartic ",j," minimal ",R," point ",h);if(#h,my(z=m[2]*n[2]*[h[1][1],1]~,u=z[1]/z[2],t);if(!issquare(subst(v,x,u),&t),error("bad map"));my(P=subst(subst(C[j][2],x,u),y,t));if(!ellisoncurve(E,P),error("bad point"));print("new generator ",Q," ",P)););}
quit;
