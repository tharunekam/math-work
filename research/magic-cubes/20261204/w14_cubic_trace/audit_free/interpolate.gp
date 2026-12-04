default(parisize,100000000);
f(w,z)={my(d=1-x^3,n=3*x*(1-x^3+x^6),h=1-6*x^3+3*x^6+x^9,k=1+3*x^3-6*x^6+x^9);(n*w)^3-3*n*k^2*w^2+3*d*n^2*k*w+h^3*z-d*k^3}
{for(t=1,2,
 my(arg=vector(175,i,i-88),vals=vector(175,i,my(w=arg[i],g=f(w,if(t==1,8*w^3-6*w^2,8-6*w)));-polresultant(g,deriv(g),x)));
 my(del=polinterpolate(arg,vals,'w));
 for(q=100,101,my(w=q,g=f(w,if(t==1,8*w^3-6*w^2,8-6*w))); if(subst(del,'w,w)!=-polresultant(g,deriv(g),x),error("interpolation")));
 my(sq=del/gcd(del,deriv(del,'w))); if(subst(sq,'w,1)!=0,error("endpoint"));sq=sq/('w-1);
 print(Vec(sq/content(sq)));
)}
quit
