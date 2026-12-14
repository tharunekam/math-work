function experiment(){
 const pools=[[7,13,19,31,37],[7,13,19,31,37,43,61],[7,13,19,31,37,43,61,67,73],[7,13,19,31,37,43,61,67,73,79,97],[7,13,19,109,313],[7,13,19,109,127,313,1009],[7,13,19,109,127,313,337,1009,2017]];
 const add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c-b*d],conj=([x,y])=>[x-y,-y],norm=([x,y])=>x*x-x*y+y*y,scale=(a,k)=>a.map(x=>x*k),mod=(x,p)=>(x%p+p)%p,abs=x=>x<0n?-x:x,gcd=(x,y)=>y?gcd(y,x%y):abs(x),pop=m=>m.toString(2).replace(/0/g,"").length,cmp=(a,b)=>a<b?-1:a>b?1:0,key=a=>a.join(","); 
 let seed=183740123;const rnd=k=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%k};
 function alpha(p){for(let x=0;x<=2*Math.ceil(Math.sqrt(p));x++)for(let y=-2*Math.ceil(Math.sqrt(p));y<=2*Math.ceil(Math.sqrt(p));y++)if(x*x-x*y+y*y===p)return [BigInt(x),BigInt(y)];throw p}
 const round=(a,b)=>a<0n?-round(-a,b):(2n*a+b)/(2n*b);
 function pal(A,B){let M=new Map();for(const a of A)for(const b of B){let L=norm(sub(a.xy,b.xy));if(L===0n)throw "overlap";M.set(L,(M.get(L)||0)+1)}return M}
 function stats(A,B,P,tag,prod,all){
  let M=pal(A,B),g=0n,X=0n,R=0n,act=0,cover=0,min=Infinity,max=0,shared=0n;
  for(let [l,c] of M){g=gcd(g,l);if(l>X)X=l;let j=0;P.forEach((p,i)=>{if(l%p===0n){j++;act|=1<<i}});if(j)cover+=c;min=Math.min(min,j);max=Math.max(max,j)}
  for(const a of [...A,...B]){if(tag(a.xy)!==a.t)throw "tag";let n=norm(a.xy);if(n>R)R=n}
  let ma=new Map(),mb=new Map();for(let a of A)ma.set(a.t,(ma.get(a.t)||0)+1);for(let b of B)mb.set(b.t,(mb.get(b.t)||0)+1);for(let [t,q] of ma)if(mb.has(t))shared+=BigInt(q);
  return {n:A.length,K:M.size,X:String(X),R2:String(R),P:String(prod(all)),subperiod:R<prod(all)**2n,gcd:String(g),active:pop(act),covered:cover,minDiv:min,maxDiv:max,commonCells:[...ma.keys()].filter(t=>mb.has(t)).length,sharedMass:String(shared),A:A.map(a=>[a.t,...a.xy.map(String)]),B:B.map(a=>[a.t,...a.xy.map(String)])}
 }
 let out=[];
 for(let ps of pools)for(let shifted of [false,true]){
  let b=ps.length,h=(b+1)/2,all=(1<<b)-1,P=ps.map(BigInt),G=ps.map(alpha),roots=P.map((p,i)=>{for(let z=0n;z<p;z++)if(mod(z*z+z+1n,p)===0n&&mod(G[i][0]+z*G[i][1],p)===0n)return z;throw "root"}),offset=P.map((p,i)=>shifted?BigInt(1+(i*i+3*i+1)%(Number(p)-1)):0n);
  const evalL=(z,i)=>mod(z[0]+roots[i]*z[1],P[i]),tag=z=>P.reduce((s,p,i)=>evalL(z,i)===offset[i]?s|(1<<i):s,0),prod=m=>P.reduce((s,p,i)=>m>>i&1?s*p:s,1n);
  let C=[];
  for(let t=1;t<=all;t++)if(pop(t)===h){
   let g=[1n,0n],z=[0n,0n];
   for(let i=0;i<b;i++)if(t>>i&1){let k=0n;while(mod(evalL(z,i)+k*evalL(g,i),P[i])!==offset[i]){k++;if(k>=P[i])throw "coset"}z=add(z,scale(g,k));g=mul(g,G[i])}
   let w=mul(z,conj(g)),q=w.map(x=>round(x,norm(g)));z=sub(z,mul(g,q));let points=[];
   for(let x=-5;x<=5;x++)for(let y=-5;y<=5;y++){let xy=add(z,mul(g,[BigInt(x),BigInt(y)]));if(tag(xy)===t)points.push({t,xy})}
   points.sort((a,b)=>cmp(norm(a.xy),norm(b.xy))||key(a.xy).localeCompare(key(b.xy)));if(points.length>=12)C.push({t,points});
  }
  for(let quota of [2,4]){
   C.sort((a,b)=>cmp(norm(a.points[quota-1].xy),norm(b.points[quota-1].xy))||a.t-b.t);
   let c=Math.min(32,Math.floor(C.length/2)*2),cells=C.slice(0,c);
   // Include all selected primes in at least one chosen cell if possible, without changing the size.
   for(let i=0;i<b;i++)if(!cells.some(x=>x.t>>i&1)){let replacement=C.find(x=>x.t>>i&1&&!cells.includes(x));if(replacement)cells[c-1]=replacement}
   let A=[],B=[];for(let i=0;i<c;i++)(i%2?B:A).push(...cells[i].points.slice(0,quota));
   let init=stats(A,B,P,tag,prod,all),R=BigInt(init.R2),M=pal(A,B);
   // Exchange coordinates within a fixed disjoint support, preserving the radius ceiling.
   let cellMap=new Map(cells.map(c=>[c.t,c.points.filter(a=>norm(a.xy)<=R)]));
   let accepts=0;
   for(let k=0;k<1200;k++){
    let [U,V]=rnd(2)?[A,B]:[B,A],i=rnd(U.length),old=U[i],cand=cellMap.get(old.t),a=cand[rnd(cand.length)];if(U.some(x=>key(x.xy)===key(a.xy)))continue;
    for(let z of V){let l=norm(sub(old.xy,z.xy)),c=M.get(l);if(c===1)M.delete(l);else M.set(l,c-1)}
    for(let z of V){let l=norm(sub(a.xy,z.xy));M.set(l,(M.get(l)||0)+1)}
    let after=M.size;
    // Compute exact old size from old labels that are absent after removal.
    // Instead use exact comparison after undo and restore if accepted.
    for(let z of V){let l=norm(sub(a.xy,z.xy)),c=M.get(l);if(c===1)M.delete(l);else M.set(l,c-1)}
    for(let z of V){let l=norm(sub(old.xy,z.xy));M.set(l,(M.get(l)||0)+1)}
    if(after<M.size){for(let z of V){let l=norm(sub(old.xy,z.xy)),c=M.get(l);if(c===1)M.delete(l);else M.set(l,c-1)}for(let z of V){let l=norm(sub(a.xy,z.xy));M.set(l,(M.get(l)||0)+1)}U[i]=a;accepts++}
   }
   // Color swaps of two whole equal-quota cells. Only accept complete palette improvements.
   let colorSwaps=0;
   for(let k=0;k<48;k++){let t=A[rnd(A.length)].t,s=B[rnd(B.length)].t;let a=A.filter(z=>z.t!==t).concat(B.filter(z=>z.t===s)),d=B.filter(z=>z.t!==s).concat(A.filter(z=>z.t===t));let L=pal(a,d);if(L.size<M.size){A=a;B=d;M=L;colorSwaps++}}
   let final=stats(A,B,P,tag,prod,all);if(final.K!==M.size||final.K>init.K||final.commonCells!==0)throw "optimization";
   // Same-size full common support control, using the c/2 nearest cells with two colors.
   let CA=[],CB=[];for(let cell of C.slice(0,c/2)){CA.push(...cell.points.slice(0,2*quota).filter((_,i)=>i%2===0));CB.push(...cell.points.slice(0,2*quota).filter((_,i)=>i%2===1))}
   let control=stats(CA,CB,P,tag,prod,all);
   let compact=[];for(let x=-15;x<=15;x++)for(let y=-15;y<=15;y++)compact.push({xy:[BigInt(x),BigInt(y)]});compact.sort((a,b)=>cmp(norm(a.xy),norm(b.xy))||key(a.xy).localeCompare(key(b.xy)));let U=compact.slice(0,2*A.length),compactK=pal(U.filter((_,i)=>i%2===0),U.filter((_,i)=>i%2===1)).size;
   out.push({ps,h,offset:offset.map(String),roots:roots.map(String),quota,accepts,colorSwaps,initial:init,final,control,compactK});
  }
 }
 return out;
} 
console.log(JSON.stringify(experiment(),null,2));
