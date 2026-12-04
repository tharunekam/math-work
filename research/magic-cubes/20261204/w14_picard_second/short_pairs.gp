s=readstr("opposite.gp");for(i=1,6,eval(s[i]));
E=ellinit([0,0,0,0,-432*d^2]);A=p;B=q;
{sq(f,e)=my(g=gcd(f,deriv(f)),w=f/g,u=1,v=1,i=1);w/=pollead(w);g/=pollead(g);
while(poldegree(w)>0,my(b=gcd(g,w));b/=pollead(b);my(part=w/b,j=(i*e)%3);if(j==1,u*=part,if(j==2,v*=part));w=b;g/=b;i++);[u,v];}
{screen(F)=my(a0=F[2],b0=F[3],n1=poldegree(a0),n2=poldegree(b0),dn=n1+2*n2,out=[999,0]);
forprime(p=7,73,if(p%3!=1,next);my(a,b,c,ab);iferr(a=a0*Mod(1,p);b=b0*Mod(1,p);c=F[1]*Mod(1,p);ab=a*b,ex,next);
if(c==0||poldegree(ab)!=n1+n2||poldegree(gcd(ab,deriv(ab)))!=0,next);my(tr=ellap(ellinit([0,0,0,0,-432]),p),mu=0);
for(k=1,2,my(h=ceil(k*dn/3)-1-if(k==2,n2,0),poly=c^(k*((p-1)/3))*a^(k*((p-1)/3))*b^(((2*k)%3)*((p-1)/3)),M=matrix(h,h,i,j,polcoef(poly,p*i-j)));mu+=valuation(charpoly(M,'x),'x-Mod(tr,p)));if(mu<out[1],out=[mu,p]);if(mu==2,break));out;}
{Ind=[[-3,-2],[-2,-3],[0,1],[0,2],[1,-1],[1,0],[1,1]];S=vector(#Ind,i,row(elladd(E,ellmul(E,A,Ind[i][1]),ellmul(E,B,Ind[i][2]))));for(i=1,#Ind,for(j=i+1,#Ind,my(D=S[i][1]^3-S[j][1]^3,N=numerator(D),Dn=denominator(D),n=sq(N,1),dd=sq(Dn,-1),F=[pollead(N)/pollead(Dn),n[1]*dd[1],n[2]*dd[2]],res=screen(F));print("indices ",[Ind[i],Ind[j]]," branched polynomial degrees ",[poldegree(F[2]),poldegree(F[3])]," Q-rank upper and prime ",res)));}
quit;
