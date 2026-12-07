default(parisizemax,2000000000);
j=105933;r=-465815;z=-519610;t=6*j;n=210768;
E=ellinit([0,0,0,-t^2,t^3*(n-2*j^3+2*j)]);P=[-t*z,t^2*r];
if(!ellisoncurve(E,P),error("point off fiber"));
print("j=",j," P=",P," raw model=",E[1..5]," local2=",elllocalred(E,2)," minimal=",ellminimalmodel(E)[1..5]," tors=",elltors(E));
R=ellrank(E,0,[P]);print("rank with given point ",R);
S=ellsaturation(E,[P],2);print("2-saturation ",S);
print("end ",j);
quit
