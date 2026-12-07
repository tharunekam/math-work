const sum=(a,f)=>a.reduce((v,x,i)=>v+f(x,i),0n), sq=x=>x*x;
function gcd(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
const lcm=(a,b)=>a/gcd(a,b)*b;
let matrices=0,checks=0,byDegree=0,strictByDegree=0,strictTail=0;
function inspect(p,q,mask){
 const A=sum(p,x=>x),B=sum(q,x=>x),P=A*B,n=p.length,m=q.length;
 const x=p.map((_,i)=>q.map((_,j)=>BigInt((mask>>(i*m+j))&1))),
 U=x.map(row=>sum(q,(v,j)=>v*row[j])),V=q.map((_,j)=>sum(p,(v,i)=>v*(1n-x[i][j])));
 let trueQ=0n;for(let i=0;i<n;i++)for(let k=i+1;k<n;k++)for(let j=0;j<m;j++)for(let l=j+1;l<m;l++)if(x[i][j]===x[k][l]&&x[i][l]===x[k][j]&&x[i][j]!==x[i][l])trueQ+=p[i]*p[k]*q[j]*q[l];
 function groups(labels,w,degs){const ls=[...new Set(labels)],map=labels.map(y=>ls.indexOf(y));return {map,weight:ls.map((_,k)=>sum(w,(v,i)=>map[i]===k?v:0n)),out:ls.map((_,k)=>sum(w,(v,i)=>map[i]===k?v*degs[i]:0n))};}
 function verify(al,bl,exactDeg){
  const a=groups(al,p,U),b=groups(bl,q,V);const L=a.weight.flatMap(v=>b.weight.map(w=>v*w)).reduce(lcm,1n),L2=sq(L),L4=sq(L2);
  const W=a.weight.map((v,s)=>b.weight.map((w,t)=>sum(p,(pi,i)=>a.map[i]===s?pi*sum(q,(qj,j)=>b.map[j]===t?qj*x[i][j]:0n):0n)*(L/(v*w))));
  const va=A*sum(p,(v,i)=>v*sq(L*U[i]-a.out[a.map[i]]*(L/a.weight[a.map[i]])));
  const vb=B*sum(q,(v,j)=>v*sq(L*V[j]-b.out[b.map[j]]*(L/b.weight[b.map[j]])));
  let coarse=0n;for(let s=0;s<a.weight.length;s++)for(let k=0;k<a.weight.length;k++)for(let t=0;t<b.weight.length;t++)for(let l=0;l<b.weight.length;l++){
   const e=W[s][t],f=W[s][l],g=W[k][t],h=W[k][l];coarse+=a.weight[s]*a.weight[k]*b.weight[t]*b.weight[l]*(e*(L-f)*(L-g)*h+(L-e)*f*g*(L-h));
  }
  const tail=4n*(sq(va)+sq(vb)),gap=(8n*trueQ*L4-2n*coarse+2n*(va+vb)*L2)*sq(P)-tail;
  if(gap<0n)throw Error("compression lower bound");if(exactDeg){byDegree++;if(va||vb)throw Error("exact-degree partition");if(gap>0n)strictByDegree++;}if(tail)strictTail++;checks++;
 }
 verify(U,V,true);verify(U.map(z=>z<=2n),V.map(z=>z<=3n),false);verify(U.map(()=>0),V.map(()=>0),false);matrices++;
}
for(const [n,m] of [[2,2],[2,3],[3,2],[3,3],[3,4]])for(let k=0;k<2**(n*m);k++)for(let c=0;c<3;c++){const p=Array.from({length:n},(_,i)=>BigInt(1+(3*i+2*c+i*c)%4)),q=Array.from({length:m},(_,j)=>BigInt(1+(j+c+j*c)%4));inspect(p,q,k);}
console.log(JSON.stringify({matrices,checks,byDegree,strictByDegree,strictTail},null,2));
