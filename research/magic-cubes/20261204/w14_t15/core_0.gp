default(parisizemax,536870912);
d=79347865455;h=2;W(a,b)=[12*d/(a-b),36*d*(a+b)/(a-b)];
G=[W(8606/h,1376/h),W(10751/h,8471/h)];E=ellinit([0,0,0,0,-432*d^2]);print("d ",d," controls ",G," reg ",matdet(ellheightmatrix(E,G)));print("rank ",ellrank(E,0,G)," torsion ",elltors(E));quit;
