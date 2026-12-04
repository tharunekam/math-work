default(parisizemax,536870912);
d=8440762215755;h=1;W(a,b)=[12*d/(a-b),36*d*(a+b)/(a-b)];
G=[W(20371/h,2336/h),W(22516/h,14381/h)];E=ellinit([0,0,0,0,-432*d^2]);print("d ",d," controls ",G," reg ",matdet(ellheightmatrix(E,G)));print("rank ",ellrank(E,0,G)," torsion ",elltors(E));quit;
