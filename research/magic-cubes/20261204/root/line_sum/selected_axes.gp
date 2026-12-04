d=23529961; E=ellinit([0,0,0,0,-432*d^2]); G=[[643188,-164012940],[775713,-477063495]]; if(!vecmin(vector(#G,i,ellisoncurve(E,G[i]))),error("curve mismatch")); R=ellrank(E,1,G); print("axis ",d," visible ",#G," rank ",R," tors ",elltors(E));
d=679357; E=ellinit([0,0,0,0,-432*d^2]); G=[[73444,-14027804],[291153/4,-109182375/8],[68628,-11128572],[62049,-6286041]]; if(!vecmin(vector(#G,i,ellisoncurve(E,G[i]))),error("curve mismatch")); R=ellrank(E,1,G); print("axis ",d," visible ",#G," rank ",R," tors ",elltors(E));
d=737893; E=ellinit([0,0,0,0,-432*d^2]); G=[[71409,-11354031],[62868,-3641508]]; if(!vecmin(vector(#G,i,ellisoncurve(E,G[i]))),error("curve mismatch")); R=ellrank(E,1,G); print("axis ",d," visible ",#G," rank ",R," tors ",elltors(E));
quit;
