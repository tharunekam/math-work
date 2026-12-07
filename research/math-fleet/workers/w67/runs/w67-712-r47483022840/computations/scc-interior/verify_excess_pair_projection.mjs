function row(p,b,mask,t){const n=p.length,m=b.length,sum=xs=>xs.reduce((a,v)=>a+v,0n),pos=x=>x>0n?x:0n;
 const A=sum(p),B=sum(b),edge=(i,j)=>!!(mask&(1<<(i*m+j))),U=p.map((_,i)=>sum(b.map((v,j)=>edge(i,j)?v:0n))),
 V=b.map((_,j)=>sum(p.map((v,i)=>edge(i,j)?0n:v))),r=U.map(x=>pos(t-x)),e=U.map(x=>pos(x-t)),rb=V.map(x=>pos(t-x)),eb=V.map(x=>pos(x-t));
 const z=sum(p.map((v,i)=>v*r[i])),T=sum(p.map((v,i)=>v*e[i])),D=sum(p.map((v,i)=>v*r[i]**2n)),E=sum(p.map((v,i)=>v*e[i]**2n));
 const zb=sum(b.map((v,j)=>v*rb[j])),db=sum(b.map((v,j)=>v*rb[j]**2n)),wb=sum(b.map((v,j)=>v*eb[j]*(A-V[j])));
 const J=sum(p.map((v,i)=>v*e[i]*sum(b.map((u,j)=>edge(i,j)?0n:u*rb[j])))),
 L=sum(b.map((v,j)=>v*eb[j]*sum(p.map((u,i)=>edge(i,j)?u*e[i]:0n))));
 let S=0n,H=0n,S2=0n,F=0n;for(let i=0;i<n;i++)for(let k=0;k<n;k++){const s=sum(b.map((v,j)=>edge(i,j)!==edge(k,j)?v:0n)),w=p[i]*p[k];
 S+=w*s;S2+=w*s*s;H+=w*s*e[i];F+=w*s*r[i];}
 const K=A*H-T*S,R=A*F-z*S,Ve=A*E-T*T,Vr=A*D-z*z;
 if(K!==(A-2n*t)*(T*(T-z)-A*E)+2n*T*(db-t*zb-wb)+2n*A*(L+J))throw Error("excess covariance identity");
 let tests=0;for(const u of [-1n,0n,1n,2n])for(const v of [-1n,0n,1n,2n]){const lhs=A*A*S2-S*S-4n*A*(u*R+v*K)+2n*A*A*(u*u*Vr+v*v*Ve-2n*u*v*z*T);if(lhs<0n)throw Error("two-slope bound");tests++;}
 return {A,B,T,z,E,D,J,L,K,Ve,tests};}
function opposite(a,b,m){let v=0;for(let i=0;i<a;i++)for(let j=0;j<b;j++)if(!(m&(1<<(i*b+j))))v|=1<<(j*a+i);return v;}
const totals={instances:0,twoSlopeTests:0,positiveExcessPair:0,nonzeroExcessCovariance:0};
for(const [a,b] of [[2,2],[2,3],[3,2],[3,3]])for(let s=0;s<5;s++){const p=Array.from({length:a},(_,i)=>BigInt(1+(s+2*i+i*s)%5)),q=Array.from({length:b},(_,i)=>BigInt(1+(2*s+3*i+i*s)%6));for(let m=0;m<(1<<(a*b));m++)for(const t of [1n,3n,5n,7n,9n]){
 const x=row(p,q,m,t),y=row(q,p,opposite(a,b,m),t);if(x.L+y.L!==x.T*y.T)throw Error("paired excess orientations");
 totals.instances++;totals.twoSlopeTests+=x.tests+y.tests;totals.positiveExcessPair+=Number(x.T*y.T>0n);totals.nonzeroExcessCovariance+=Number(x.K!==0n||y.K!==0n);}}
console.log(JSON.stringify(totals,null,2));
