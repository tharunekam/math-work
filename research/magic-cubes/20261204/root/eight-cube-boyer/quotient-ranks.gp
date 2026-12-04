default(realprecision,60);
{V=[51,72,115];for(i=1,3,j=i%3+1;k=j%3+1;a=V[j]^3-V[i]^3;b=V[k]^3-V[i]^3;c=4*b/a-2;for(s=1,2,t=if(s==1,c-2,c+2);E=ellinit([0,9,0,if(s==1,-6*t,6*t),t^2]);M=ellminimalmodel(E,&ch);print("OFFSETS ",a," ",b," SIGN ",s," MINIMAL ",M[1..5]," CHANGE ",ch," RANK ",ellrank(M,2)," TORS ",elltors(M))));}
