P=2*m*t^3+3*t+m;Q=t^3+3*m*t^2+2;q=t^3-1;h=((2*m-1)*t+m-2)*((4*m^2+2*m+1)*t^2-2*(m^2-m+1)*t+m^2+2*m+4);
if(P^3-Q^3!=q^2*h,error("factor"));
print("cubic discriminant ",factor(poldisc(h,t))," cross-resultant ",factor(polresultant(q,h,t)));
cubes(z,q)=if(!z,1,if(z^((q-1)/3)==1,3,0));
counts(m,p,k,kap)={my(g=ffgen(ffinit(p,k),'z),q=p^k,C=0,lc=(2*m-1)*(4*m^2+2*m+1));for(v=0,q-1,my(t=0*g,w=v);for(j=0,k-1,t+=(w%p)*g^j;w=w\p);my(P=2*m*t^3+3*t+m,Q=t^3+3*m*t^2+2);C+=cubes((P^3-Q^3)/kap,q));C+cubes((lc+0*g)/kap,q)};
{for(i=1,3,my(m=[0,-2,-1/2][i],found=0);for(kap=1,5,my(per=ellap(ellinit([0,0,0,0,-432*kap^2]),13),ell=x^2-per*x+13,ns=vector(4,k,counts(m,13,k,kap)),pows=vector(4,k,13^k+1-ns[k]),cc=vector(9));cc[1]=1;for(n=1,4,cc[n+1]=-sum(k=1,n,cc[n-k+1]*pows[k])/n;cc[9-n]=13^(4-n)*cc[n+1]);cc[9]=13^4;my(F=Pol(cc));if(F%ell!=0,error("known section missing"));if(F%(ell^2)!=0,print(m," twist ",kap," counts ",ns," char ",F," target ",ell," multiplicity 1");found=1;break));if(!found,error("no exclusion")));}
quit;
