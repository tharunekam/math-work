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
 return [K!==0n,2n*Udist*C!==H*S,vr!==0n];}
const counts={cases:0,nonzeroFull:0,nonzeroDistinct:0,nonconstantResidual:0};
for(const [a,b] of [[2,2],[2,3],[3,2],[3,3]])for(let k=0;k<5;k++){
 const p=Array.from({length:a},(_,i)=>BigInt(1+(k+2*i+i*k)%5)),w=Array.from({length:b},(_,i)=>BigInt(1+(2*k+3*i+k*i)%6));
 for(let m=0;m<2**(a*b);m++)for(const t of [1n,3n,5n,7n,9n]){const [x,y,v]=check(p,w,m,t);counts.cases++;counts.nonzeroFull+=Number(x);counts.nonzeroDistinct+=Number(y);counts.nonconstantResidual+=Number(v);}
}
console.log(JSON.stringify(counts,null,2));
