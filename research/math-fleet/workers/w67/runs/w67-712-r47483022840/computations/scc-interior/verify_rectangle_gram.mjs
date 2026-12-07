const sum=(a,f)=>a.reduce((v,x,i)=>v+f(x,i),0n);
const sq=x=>x*x;
const sup=(a,b)=>a>b?a:b, inf=(a,b)=>a<b?a:b;
let cases=0, nonsingular=0, forced=0, priced=0, positivePrice=0;
function inspect(p,q,mask,threshold){
 const n=p.length,m=q.length,A=sum(p,v=>v),B=sum(q,v=>v),P=A*B;
 const X=p.map((_,i)=>q.map((_,j)=>BigInt((mask>>(m*i+j))&1)));
 const U=X.map(row=>sum(q,(v,j)=>v*row[j]));
 const V=q.map((_,j)=>sum(p,(v,i)=>v*(1n-X[i][j])));
 const K=sum(p,(v,i)=>v*U[i]),H=X.map((row,i)=>row.map((x,j)=>P*x-A*U[i]-B*(A-V[j])+K));
 const E=sum(p,(v,i)=>v*sum(p,(w,k)=>w*sq(sum(q,(z,j)=>z*H[i][j]*H[k][j]))));
 const a=p.map((_,i)=>Number(U[i]>threshold)),b=q.map((_,j)=>Number(V[j]>threshold));
 function levels(gg,weights){return [0,1].map(s=>sum(weights,(v,i)=>gg[i]===s?v:0n));}
 const ap=levels(a,p),bq=levels(b,q);
 const box=[[],[]],actual=[[],[]];
 for(let s=0;s<2;s++)for(let t=0;t<2;t++){
  const mass=ap[s]*bq[t],Q=sum(p,(v,i)=>a[i]===s?v*sum(q,(w,j)=>b[j]===t?w*(A*U[i]+B*(A-V[j])-K):0n):0n);
  const G=sum(p,(v,i)=>a[i]===s?v*sum(q,(w,j)=>b[j]===t?w*H[i][j]:0n):0n);actual[s][t]=G;
  const l=-Q,u=P*mass-Q;box[s][t]=s===t?[l,u]:[-u,-l];
  if(G<l||G>u)throw Error("cell capacity");
 }
 const c=actual[0][0],L=box.flat().map(x=>x[0]).reduce(sup),R=box.flat().map(x=>x[1]).reduce(inf);
 if(L>c||c>R||actual[0][1]!==-c||actual[1][0]!==-c||actual[1][1]!==c)throw Error("one circulation");
 const h=sup(0n,sup(L,-R)),fa=ap[0]*ap[1],gb=bq[0]*bq[1];
 if(fa*gb){nonsingular++;if(h)forced++;if(E*sq(fa*gb)<P*P*sq(sq(c))||sq(c)<sq(h))throw Error("rectangle Gram");}
 const r=U.map(u=>sup(0n,threshold-u)),e=V.map(v=>sup(0n,v-threshold));
 const Z=sum(p,(v,i)=>v*r[i]),D=sum(p,(v,i)=>v*sq(r[i])),T=sum(q,(v,j)=>v*e[j]),S=sum(q,(v,j)=>v*sq(e[j]));
 const J=sum(p,(v,i)=>v*r[i]*sum(q,(w,j)=>w*e[j]*X[i][j]));
 const hcharge=sum(p,(v,i)=>v*r[i]*sum(q,(w,j)=>w*e[j]*H[i][j]));
 const predicted=(P-K)*Z*T+A*(threshold*Z-D)*T-B*Z*(threshold*T+S);
 if(hcharge!==P*J-predicted)throw Error("residual excess prediction");
 const F=A*D-Z*Z,G=B*S-T*T;if(F*G){priced++;if(hcharge)positivePrice++;if(E*sq(F*G)<P*P*sq(sq(hcharge)))throw Error("charge Gram");}
 cases++;
}
for(const [n,m] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let mask=0;mask<2**(n*m);mask++)for(let seed=0;seed<4;seed++){
 const p=Array.from({length:n},(_,i)=>BigInt(1+(i*5+seed*3+i*seed)%4)),q=Array.from({length:m},(_,j)=>BigInt(1+(j*7+seed+j*seed)%4));
 for(const t of [1n,3n,5n])inspect(p,q,mask,t);
}
console.log(JSON.stringify({cases,nonsingular,forced,priced,positivePrice},null,2));
