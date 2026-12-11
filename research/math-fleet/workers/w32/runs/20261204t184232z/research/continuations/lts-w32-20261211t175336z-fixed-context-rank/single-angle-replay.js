function singleAngleReplay(){
const seed=[[[1,14],[-17,-36]],[[1,24],[-29,-62]],[[1,94],[-113,-244]],[[1,224],[-269,-582]],[[1,264],[-317,-686]],[[1,544],[-653,-1414]]].map(r=>r.map(z=>z.map(BigInt)));
const ctx=[[[3,2],[1,2]],[[2,1],[2,3]]].map(r=>r.map(z=>z.map(BigInt))),tail=[21n,26n],one=[1n,0n];
const N=z=>z[0]**2n+z[1]**2n,mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]],add=(z,w)=>[z[0]+w[0],z[1]+w[1]],bar=z=>[z[0],-z[1]],bit=(t,i)=>(t>>i)&1,pc=t=>{let n=0;while(t){n+=t&1;t>>=1}return n},assert=(c,s)=>{if(!c)throw Error(s)},pow=(z,n)=>{let w=one;while(n--)w=mul(w,z);return w},f=(r,b)=>mul([N(r[b]),0n],r[1-b]),inc=(m,k)=>m.set(k,(m.get(k)||0)+1);
const cases=[],lattices=[];
function mod(a,p){return (a%p+p)%p}
function mpow(a,n,p){if(n<0)n=mod(n,p-1n);let r=1n;a=mod(a,p);while(n){if(n%2n)r=r*a%p;a=a*a%p;n/=2n}return r}
function inv(a,p){return mpow(a,p-2n,p)}
for(let i=0;i<seed.length;i++)for(let j=0;j<2;j++){
 let z=seed[i][j],p=N(z)/(j?5n:1n),s=mod(-z[0]*inv(z[1],p),p);assert(mod(s*s+1n,p)===0n,"sqrt minus one");
 for(let r of [s,p-s]){
  let a=mod((7n-4n*r)*inv(13n,p),p),b=mod((7n-4n*r)*inv(5n,p),p);
  let cap=Math.floor(Math.sqrt(Number(p-1n)))+1,B=new Map(),first=cap+1;
  for(let k=-cap;k<=cap;k++){let v=mpow(b,BigInt(k),p);if(v===1n&&k)first=Math.min(first,Math.abs(k));if(!B.has(v)||Math.abs(k)<Math.abs(B.get(v)))B.set(v,k)}
  let best=[first,0,first];for(let k=-cap;k<=cap;k++)if(k){let l=B.get(mpow(a,BigInt(-k),p));if(l!==undefined&&Math.max(Math.abs(k),Math.abs(l))<best[0])best=[Math.max(Math.abs(k),Math.abs(l)),k,l]}
  let [lam,x,y]=best;assert(lam<=cap&&mpow(a,BigInt(x),p)*mpow(b,BigInt(y),p)%p===1n,"lattice witness");assert(p<=4n*13n**BigInt(2*lam),"integer norm bound");
  let occ={};for(let m of [1,3,5,7,15,31]){let counts=new Map();for(let k=0;k<=m;k++)for(let l=0;l<=m;l++)inc(counts,mpow(a,BigInt(k),p)*mpow(b,BigInt(l),p)%p);let max=Math.max(...counts.values());assert(max<=Math.ceil((m+1)/lam)**2,"packing");occ[m]=max}
  lattices.push({row:i,slot:j,p:Number(p),s:Number(r),a:Number(a),b:Number(b),lam,witness:[x,y],maxOccupancies:occ})
 }
}
for(let [L,m] of [[4,1],[4,3],[4,5],[4,7],[6,3]])for(let control of [false,true]){
 let rows=seed.slice(0,L).map((r,i)=>[r[0],control&&i%2===0?bar(r[1]):r[1]]),privateP=rows.map(r=>[N(r[0]),N(r[1])/5n]),C=new Map(),pairs=[];
 for(let k=0;k<=m;k++)for(let l=0;l<=m;l++){C.set(`${k},${l}`,mul(mul(pow(f(ctx[0],0),m-k),pow(f(ctx[0],1),k)),mul(pow(f(ctx[1],0),m-l),pow(f(ctx[1],1),l))));if((k+l)%2)pairs.push([k,l])}
 let raw=(t,k,l)=>mul(rows.reduce((z,r,i)=>mul(z,f(r,bit(t,i))),tail),C.get(`${k},${l}`));
 let A=[],B=[],pa=new Map(),pb=new Map();for(let t=0;t<1<<L;t++)for(let k=0;k<=m;k++)for(let l=0;l<=m;l++)if(pc(t)%2===(k+l)%2){let z=raw(t,k,l),c=pc(t)%2,p={t,k,l,z};(c?B:A).push(p);(c?pb:pa).set(`${t},${k},${l}`,p)}
 let n=A.length;assert(n===B.length&&n===2**(L-2)*(m+1)**2,"balanced single angle");
 let D=(a,b)=>{let d=N(add(a.z,b.z));assert(d>0n&&d%4n===0n,"distance");return d/4n},full=new Set(),minA=n,rev=B.map(()=>new Set());
 for(let a of A){let pin=new Set();B.forEach((b,j)=>{let d=D(a,b);full.add(d);pin.add(d);rev[j].add(d)});minA=Math.min(minA,pin.size)}
 let anchors=[],checks=0,congruenceChecks=0;
 for(let i=0;i<L;i++){
  let residual=new Map(),maxContext=0,maxR=0n,Q=N(tail),fiber=new Map(),budget=new Map(),weightNumerator=0n;
  for(let h=0;h<L;h++)if(h!==i)Q*=N(rows[h][0])*N(rows[h][1]);
  for(let b=0;b<2;b++){let cnt=new Map(),a=mul(f(rows[i],b),C.get("0,0"));for(let [k,l] of pairs){let z=mul(f(rows[i],1-b),C.get(`${k},${l}`)),R=N(add(a,z));assert(R>0n,"residual positive");residual.set(`${b},${k},${l}`,R);inc(cnt,R);maxR=R>maxR?R:maxR}
   maxContext=Math.max(maxContext,...cnt.values());
   for(let h=0;h<L;h++)if(h!==i)for(let j=0;j<2;j++)for(let [k,l] of pairs){
    let p=privateP[h][j],R=residual.get(`${b},${k},${l}`),ok=false;
    for(let lat of lattices.filter(x=>x.row===h&&x.slot===j)){
     let s=BigInt(lat.s),evalZ=z=>mod(z[0]+s*z[1],p),left=evalZ(f(rows[i],b)),right=evalZ(f(rows[i],1-b));assert(left!==0n&&right!==0n,"private units");
     let r=mpow(BigInt(lat.a),BigInt(k),p)*mpow(BigInt(lat.b),BigInt(l),p)%p;ok||=mod(right*r+left,p)===0n;
    }
    assert(ok===(R%p===0n),"both-component exact residual congruence");congruenceChecks++;
   }
  }
  for(let t=0;t<1<<L;t++)if(pc(t)%2===0){let b=bit(t,i),F=1n;for(let h=0;h<L;h++)if(h!==i)F*=N(rows[h][bit(t,h)]);for(let [k,l] of pairs){
   let R=residual.get(`${b},${k},${l}`),d=D(pa.get(`${t},0,0`),pb.get(`${t^(1<<i)},${k},${l}`));assert(4n*d===Q*F*R,"factor exact");
   let mask=0;for(let h=0;h<L;h++)if(h!==i&&R%privateP[h][1-bit(t,h)]===0n)mask|=1<<h;inc(budget,pc(mask));weightNumerator+=2n**BigInt(L-1-pc(mask));
   if(!fiber.has(d))fiber.set(d,[]);fiber.get(d).push([t,mask]);checks++;
  }}
  for(let items of fiber.values())for(let [t,mask] of items){assert(items.length<=maxContext*2**pc(mask),"fiber count");for(let [v] of items)assert(((t^v)&~(1<<i)&~mask)===0,"dirty row necessity")}
  let denominator=BigInt(maxContext)*2n**BigInt(L-1);assert(BigInt(fiber.size)*denominator>=weightNumerator,"weighted bound");
  let E=[...budget].reduce((s,[k,v])=>s+k*v,0)/n,upper=lattices.filter(x=>x.row<L&&x.row!==i).reduce((s,x)=>s+(1/(m+1)+1/x.lam)**2,0);assert(E<=upper+1e-12,"lattice average");
  anchors.push({row:i,anchorPalette:fiber.size,edges:n,maxFiber:Math.max(...[...fiber.values()].map(v=>v.length)),contextMaxFiber:maxContext,contextMaxResidual:String(maxR),separatedRows:privateP.filter((ps,h)=>h!==i&&ps.every(p=>p>maxR)).length,budgetHistogram:Object.fromEntries(budget),weightedLowerBoundNumerator:String(weightNumerator),weightedLowerBoundDenominator:String(denominator),actualMeanBudget:E,relationLatticeUpperBound:upper})
 }
 cases.push({L,m,control,n,K:full.size,minA,minB:Math.min(...rev.map(s=>s.size)),completeEdges:n*n,anchorChecks:checks,congruenceChecks,anchors})
}
return {cases,lattices};
}
console.log(JSON.stringify(singleAngleReplay(),null,2));
