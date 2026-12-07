n=210768;d=13173;
eligible(p,X,Y)={my(z2=Mod(36*X+3,p),rr); for(z=0,p-1,if(z^2==z2,my(w=Mod(z,p),l=z2+27*n^2-4);if(!w || !l,return(1));my(q=(864*Y-18*w+4*w^3)/(2*w^3*l));if(issquare((4*q-1)/3),return(1))));return(0);};
for(i=1,2,p=[23,71][i];e=ellinit([0,0,0,0,d^2],p);for(x=0,p-1,ys=ellordinate(e,Mod(x,p));for(j=1,#ys,y=ys[j];if(eligible(p,Mod(x,p),y),print([p,x,lift(y),ellorder(e,[Mod(x,p),y])])))));
quit
