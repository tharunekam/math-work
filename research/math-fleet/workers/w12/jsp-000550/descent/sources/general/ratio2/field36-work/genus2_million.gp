f=9*x^6+32*x^5-100*x^3+32*x+36; h=10^6;
t=getwalltime();pt=hyperellratpoints(f,h);print("HEIGHT ",h," ELAPSED ms ",getwalltime()-t," UNSIGNED AFFINE ",Set(vector(#pt,i,pt[i][1])));
