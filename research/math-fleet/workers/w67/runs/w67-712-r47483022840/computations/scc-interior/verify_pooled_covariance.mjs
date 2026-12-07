function check(p,b,mask,t){const na=p.length,nb=b.length,B=b.reduce((x,y)=>x+y),A=p.reduce((x,y)=>x+y),z=0n;
 const edge=(i,j)=>!!(mask&(1<<(i*nb+j))),sum=v=>v.reduce((x,y)=>x+y,0n),pos=x=>x>0n?x:0n;
 const U=p.map((_,i)=>sum(b.map((w,j)=>edge(i,j)?w:z))),V=b.map((_,j)=>sum(p.map((w,i)=>edge(i,j)?z:w)));
 const r=U.map(x=>pos(t-x)),f=V.map(x=>pos(t-x)),e=U.map(x=>pos(x-t)),g=V.map(x=>pos(x-t));
 const Z=sum(p.map((v,i)=>v*r[i])),D=sum(p.map((v,i)=>v*r[i]**2n)),T=sum(p.map((v,i)=>v*e[i])),I=b.map((_,j)=>sum(p.map((v,i)=>edge(i,j)?v*r[i]:z)));
 const J=sum(b.map((v,j)=>v*g[j]*I[j])),F=sum(b.map((v,j)=>v*f[j]*I[j]));
 let S=z,S2=z,C=z,Q=z,H=z,H2=z;
 for(let i=0;i<na;i++)for(let k=0;k<na;k++){const w=p[i]*p[k],s=sum(b.map((v,j)=>edge(i,j)!==edge(k,j)?v:z));S+=w*s;S2+=w*s*s;C+=w*r[i]*s;if(i!==k){const h=r[i]+r[k];H+=w*h;H2+=w*h*h;}}
 if(C!==Z*(A*t+T-Z)+(2n*t-A)*(t*Z-D)+2n*J-2n*F)throw Error("conditional identity");
 const K=A*C-Z*S,vr=A*D-Z*Z;
 if(vr*(A*A*S2-S*S)<2n*K*K)throw Error("unordered projection");
 const Udist=A*A-sum(p.map(x=>x*x)),Hraw=2n*(A*Z-sum(p.map((v,i)=>v*v*r[i]))),
 Dhat=2n*A*D+2n*Z*Z-4n*sum(p.map((v,i)=>v*v*r[i]*r[i]));
 if(H!==Hraw||H2!==Dhat||(Udist*H2-H*H)*(Udist*S2-S*S)<(2n*Udist*C-H*S)**2n)throw Error("distinct-pair projection");
 const W=sum(p.map((v,i)=>v*e[i]*(B-U[i])));return {A,Z,D,T,J,F,W,K};}
function transpose(a,b,mask){let r=0;for(let i=0;i<a;i++)for(let j=0;j<b;j++)if(!(mask&(1<<(i*b+j))))r|=1<<(j*a+i);return r;}
const result={cases:0,positiveJ:0,nonzeroCorrection:0};
for(const [a,b] of [[2,2],[2,3],[3,2],[3,3]])for(let k=0;k<5;k++){
 const p=Array.from({length:a},(_,i)=>BigInt(1+(k+2*i+i*k)%5)),w=Array.from({length:b},(_,i)=>BigInt(1+(2*k+3*i+k*i)%6));
 for(let m=0;m<2**(a*b);m++)for(const t of [1n,3n,5n,7n,9n]){const x=check(p,w,m,t),y=check(w,p,transpose(a,b,m),t),A=x.A,B=y.A;
 const rhs=B*(A-2n*t)*(A*x.D+x.Z*(x.T-x.Z))+A*(B-2n*t)*(B*y.D+y.Z*(y.T-y.Z))
  +2n*x.Z*y.Z*(A*B-(A+B)*t)+2n*B*x.Z*(y.D-y.W)+2n*A*y.Z*(x.D-x.W);
 const lhs=B*x.K+A*y.K-2n*A*B*(x.J+y.J);
 if(lhs!==rhs||x.F+y.F!==x.Z*y.Z)throw Error("paired covariance elimination");
 result.cases++;result.positiveJ+=Number(x.J+y.J>0n);result.nonzeroCorrection+=Number(rhs!==0n);
 }}
console.log(JSON.stringify(result,null,2));
