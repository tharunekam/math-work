\\ q=m/n, H_(1/q) in integral Weierstrass form.
hesse(m,n) = {my(d=n^3-m^3);return(ellinit([0,-27*n^2,0,216*n*d,-432*d^2]))};
report(m,n) = {my(E=hesse(m,n),R=ellrank(E));print(m,"/",n," model=",ellminimalmodel(E)[1..5]," rank=",R[1..2]," tors=",elltors(E)[2]);};
R=[[2,1],[3,1],[1,4],[5,1],[2,3],[3,2],[2,5],[2,7],[2,15],[15,2],[1,6],[6,1],[1,7],[7,1]];
for(i=1,#R,report(R[i][1],R[i][2]))
