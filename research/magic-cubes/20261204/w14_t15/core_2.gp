default(parisizemax,536870912);
d=193062509277365;h=1;W(a,b)=[12*d/(a-b),36*d*(a+b)/(a-b)];
G=[W(67381/h,48326/h),W(74476/h,60371/h)];E=ellinit([0,0,0,0,-432*d^2]);print("d ",d," controls ",G," reg ",matdet(ellheightmatrix(E,G)));print("rank ",ellrank(E,0,G)," torsion ",elltors(E));quit;
