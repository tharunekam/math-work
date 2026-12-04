cube_count(v,Q)=if(v==0,1,if(v^((Q-1)/3)==1,3,0));
count(r,p,k)={my(g=ffgen(ffinit(p,k),'z),Q=p^k,N=1);for(v=0,Q-1,my(n=v,x=0*g);for(j=0,k-1,x+=n%p*g^j;n=n\p);if(x^2==1,N++,N+=cube_count(x*(x^2-r)/(x^2-1),Q)));N};
weil(cs,p)={my(cc=vector(9),v=vector(4,j,p^j+1-cs[j]));cc[1]=1;for(n=1,4,cc[n+1]=-sum(j=1,n,cc[n-j+1]*v[j])/n;cc[9-n]=p^(4-n)*cc[n+1]);cc[9]=p^4;Pol(cc)};
{for(i=1,3,my(r=[9/8,1/2,-1/8][i],p=[19,7,19][i],T=[x^4-35*x^2+361,x^2-2*x+7,x^2-5*x+19][i],cs=vector(4,k,count(r,p,k)),W=weil(cs,p));if(W%T,error("missing nonisotypic factor"));print("r=",r," p=",p," counts ",cs," factors ",factor(W)));}
quit;
