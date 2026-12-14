function primitiveRepair(){
 const pools=[[7,13,19,31,37,43,61,67,73],[7,13,19,31,37,43,61,67,73,79,97],[7,13,19,31,109,127,313,337,1009,2017,4003]];
 let seed=99417321;const rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k};
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],add=([a,b],[c,d])=>[a+c,b+d],sub=(a,b)=>a.map((x,i)=>x-b[i]),N=([x,y])=>x*x-x*y+y*y,mod=(a,p)=>(a%p+p)%p,abs=a=>a<0n?-a:a,gcd=(a,b)=>b?gcd(b,a%b):abs(a),pop=m=>m.toString(2).replace(/0/g,"").length,cmp=(a,b)=>a<b?-1:a>b?1:0,round=(a,b)=>a<0n?-round(-a,b):(2n*a+b)/(2n*b);
 const alpha=p=>{for(let x=0;x<=2*Math.ceil(Math.sqrt(p));x++)for(let y=-2*Math.ceil(Math.sqrt(p));y<=2*Math.ceil(Math.sqrt(p));y++)if(x*x-x*y+y*y===p)return [BigInt(x),BigInt(y)];throw p};
 let out=[];
 for(let ps of pools)for(let shifted of [false,true]){
  let P=ps.map(BigInt),b=P.length,h=(b+1)/2,all=(1<<b)-1,G=ps.map(alpha),roots=P.map((p,i)=>{for(let t=0n;t<p;t++)if(mod(t*t+t+1n,p)===0n&&mod(G[i][0]+t*G[i][1],p)===0n)return t;throw "root"}),offset=P.map((p,i)=>shifted?BigInt(1+(i*i+3*i+1)%(Number(p)-1)):0n),f=(z,i)=>mod(z[0]+roots[i]*z[1],P[i]),tag=z=>P.reduce((m,p,i)=>f(z,i)===offset[i]?m|1<<i:m,0),prod=m=>P.reduce((s,p,i)=>m>>i&1?s*p:s,1n);
  let C=[];
  for(let t=1;t<=all;t++)if(pop(t)===h){
   let g=[1n,0n],z=[0n,0n];
   for(let i=0;i<b;i++)if(t>>i&1){let k=0n;while(mod(f(z,i)+k*f(g,i),P[i])!==offset[i]){if(++k>=P[i])throw "coset"}z=add(z,g.map(x=>x*k));g=mul(g,G[i])}
   let w=mul(z,[g[0]-g[1],-g[1]]);z=sub(z,mul(g,w.map(x=>round(x,N(g)))));let A=[];
   for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){let xy=add(z,mul(g,[BigInt(x),BigInt(y)]));if(tag(xy)===t)A.push({t,xy})}
   A.sort((a,b)=>cmp(N(a.xy),N(b.xy))||a.xy.join(",").localeCompare(b.xy.join(",")));if(A.length>=8)C.push({t,A});
  }
  const q=4,c=32;
  C.sort((a,b)=>cmp(N(a.A[q-1].xy),N(b.A[q-1].xy))||a.t-b.t);
  const miss=L=>{let u=0,i=all;for(let x of L){u|=x.t;i&=x.t}return pop(all^u)+pop(i)};
  let cells=C.slice(0,c),before=miss(cells),replaced=0;
  while(miss(cells)>0){
   let best=null;let old=miss(cells);
   for(let j=c-1;j>=0;j--)for(let a of C){if(cells.includes(a))continue;let L=cells.slice();L[j]=a;let m=miss(L);if(m>=old)continue;let R=L.reduce((v,x)=>N(x.A[q-1].xy)>v?N(x.A[q-1].xy):v,0n);if(!best||m<best.m||m===best.m&&R<best.R)best={m,R,L}}
   if(!best)throw "cannot remove common core";cells=best.L;replaced++;
  }
  let A=[],B=[];for(let i=0;i<c;i++)(i%2?B:A).push(...cells[i].A.slice(0,q));
  const histogram=(A,B)=>{let M=new Map();for(let a of A)for(let b of B){let l=N(sub(a.xy,b.xy));if(l<=0n||l%prod(a.t&b.t))throw "cover";M.set(l,(M.get(l)||0)+1)}return M};
  const stat=(A,B)=>{let M=histogram(A,B),g=0n,R=0n,X=0n,act=0;for(let l of M.keys()){g=gcd(g,l);if(l>X)X=l;P.forEach((p,i)=>{if(l%p===0n)act|=1<<i})}for(let a of [...A,...B])if(N(a.xy)>R)R=N(a.xy);return {n:A.length,K:M.size,gcd:String(g),R2:String(R),X:String(X),active:pop(act),subperiod:R<prod(all)**2n,A:A.map(a=>[a.t,...a.xy.map(String)]),B:B.map(a=>[a.t,...a.xy.map(String)])}};
  let initial=stat(A,B),R=BigInt(initial.R2),M=histogram(A,B),map=new Map(cells.map(x=>[x.t,x.A.filter(a=>N(a.xy)<=R)])),accepts=0,swaps=0;
  for(let k=0;k<600;k++){let [U,V]=rnd(2)?[A,B]:[B,A],i=rnd(U.length),cand=map.get(U[i].t),a=cand[rnd(cand.length)];if(U.some(b=>a.xy.join(",")===b.xy.join(",")))continue;let old=U[i];U[i]=a;let L=histogram(A,B);if(L.size<M.size){M=L;accepts++}else U[i]=old}
  for(let k=0;k<100;k++){let t=A[rnd(A.length)].t,s=B[rnd(B.length)].t;let U=A.filter(a=>a.t!==t).concat(B.filter(a=>a.t===s)),V=B.filter(a=>a.t!==s).concat(A.filter(a=>a.t===t)),L=histogram(U,V);if(L.size<M.size){A=U;B=V;M=L;swaps++}}
  let final=stat(A,B);out.push({ps,h,shifted,offset:offset.map(String),roots:roots.map(String),before,replaced,accepts,swaps,initial,final});
 }
 return out;
}
console.log(JSON.stringify(primitiveRepair(),null,2));
