function experiment(){
 const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return Math.abs(a)}, N=([x,y])=>x*x-x*y+y*y, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v], cj=([x,y])=>[x-y,-y], sub=([x,y],[u,v])=>[x-u,y-v], pop=x=>{let s=0;while(x){s+=x&1;x>>=1}return s}, key=p=>p.join(",");
 function check(b,msg){if(!b)throw Error(msg)}
 function generator(p){for(let x=1;x*x<=4*p;x++)for(let y=1;y*y<=4*p;y++)if(N([x,y])===p)return [x,y];throw Error("no generator "+p)}
 function prime(p){for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>1}
 let seed=8322026;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296)}
 function evalConfig(A,B,ps,P,cap){
   const S=new Set([...A,...B].map(a=>key(a.xy)));check(S.size===A.length+B.length,"disjointness");
   let labels=new Map(), group=Array.from({length:16},()=>new Set()), active=new Set(), g=0, edges=0,pins=[...A.map(()=>new Set()),...B.map(()=>new Set())], maxNorm=0;
   for(let a of [...A,...B]){maxNorm=Math.max(maxNorm,N(a.xy));check(N(a.xy)<=P*cap,"radius");check(gcd(N(a.uv),P)===1,"strict");check(Number.isSafeInteger(N(a.xy)),"safe")}
   A.forEach((a,i)=>B.forEach((b,j)=>{let d=a.tag^b.tag,L=N(sub(a.xy,b.xy));check(L>0&&Number.isSafeInteger(L),"safe label");let expected=1;ps.forEach((p,k)=>{if(!(d>>k&1))expected*=p;if(L%p===0)active.add(p)});check(gcd(L,P)===expected,"exact support");labels.set(L,(labels.get(L)||0)+1);group[d].add(L);pins[i].add(L);pins[A.length+j].add(L);g=gcd(g,L);edges++}));
   check(g===1&&active.size===ps.length,"primitive/active");check(maxNorm<P*P,"subperiod");check(group.reduce((s,x)=>s+x.size,0)===labels.size,"partition");
   const classes=Array.from({length:16},(_,t)=>[...A,...B].filter(x=>x.tag===t));
   const diam=classes.map(c=>{let D=0;for(let a of c)for(let b of c)D=Math.max(D,N(sub(a.xy,b.xy)));return D});
   const Dprod=d=>ps.reduce((v,p,k)=>v*(d>>k&1?p:1),1);
   const capFor=(t,d)=>{let z=P*Dprod(d),D=diam[t];if(z>D)return 1;let c=Math.floor(Math.sqrt(16*D/z));while((c+1)**2*z<=16*D)c++;while(c*c*z>16*D)c--;return Math.min(classes[t].length,Math.max(1,c))};
   let lower=0, old=0, each=[];
   for(let d=1;d<16;d++)if(pop(d)%2===1){let z=0;for(let t=0;t<16;t++)if(classes[t].length&&classes[t^d].length)z=Math.max(z,Math.ceil(classes[t].length/capFor(t,d)));check(z<=group[d].size,"support bound");lower+=z;each.push({d,actual:group[d].size,bound:z})}
   for(let t=0;t<16;t++){let b=0;for(let u=0;u<16;u++)if((pop(t)^pop(u))&1)b+=Math.ceil(classes[u].length/capFor(u,t^u));old=Math.max(old,b)}
   check(lower>=old&&lower<=labels.size,"aggregate");
   const maxcell=Math.max(...classes.map(c=>c.length)); const parityHyp=diam.every(D=>D*D<P*P*P);
   // Product comparisons use exact BigInt in replay, floating diagnostic here; values far from boundary.
   if(parityHyp)check(lower>=4*maxcell,"skew theorem");
   return {K:labels.size,edges,primitive:g,maxNorm,maxcell,lower,old,maxPinned:Math.max(...pins.map(s=>s.size)),minPinned:Math.min(...pins.map(s=>s.size)),diam,parityHyp,each,counts:classes.map(c=>c.length)};
 }
 const results=[];
 for(let ps of [[7,13,103,1009],[19,37,109,2017],[13,31,313,10009]]){
   ps.forEach(p=>check(prime(p)&&p%3===1,"prime"));
   const P=ps.reduce((a,b)=>a*b,1), factors=ps.map(generator);
   const gam=Array.from({length:16},(_,t)=>factors.reduce((a,b,k)=>mul(a,t>>k&1?cj(b):b),[1,0]));
   let pool=[];for(let x=-35;x<=35;x++)for(let y=-35;y<=35;y++){let uv=[x,y],v=N(uv);if(v&&gcd(v,P)===1)pool.push(uv)}
   pool.sort((a,b)=>N(a)-N(b)||a[0]-b[0]||a[1]-b[1]);
   for(let n of [24,64,128]){
     let limit=N(pool[2*(n-7)-1]), C=pool.filter(p=>N(p)<=limit), rows=[];
     const point=(t,uv)=>({tag:t,uv,xy:mul(gam[t],uv)});
     for(let mode of ["uniform","skew"]){
       let A=[],B=[];
       for(let t=0;t<16;t++){
         const q=mode==="uniform"?n/8:(t===0||t===1?n-7:1);
         const dst=pop(t)%2?B:A;
         for(let i=0;i<q;i++)dst.push(point(t,C[i]));
       }
       const before=evalConfig(A,B,ps,P,limit);
       const initial={A:A.map(x=>({tag:x.tag,uv:x.uv})),B:B.map(x=>({tag:x.tag,uv:x.uv})),stats:before};
       let H=new Map();const label=(a,b)=>N(sub(a.xy,b.xy));const change=(v,s)=>{let c=(H.get(v)||0)+s;check(c>=0,"hist");if(c)H.set(v,c);else H.delete(v)};
       for(let a of A)for(let b of B)change(label(a,b),1);
       let accepted=0,eligible=0;
       for(let rep=0;rep<1800;rep++){
         let [X,Y]=rnd(2)?[A,B]:[B,A], i=rnd(n), old=X[i],t=old.tag, uv=C[rnd(C.length)];
         // 1/5 of proposals transfer a point to another parity cell, but never empty a cell.
         if(rep%5===0&&X.filter(a=>a.tag===t).length>1){let choices=gam.map((_,i)=>i).filter(i=>pop(i)%2===pop(t)%2);t=choices[rnd(choices.length)]}
         if(X.some(x=>x.tag===t&&key(x.uv)===key(uv)))continue;
         let cand=point(t,uv), k0=H.size;eligible++;
         for(let y of Y){change(label(old,y),-1);change(label(cand,y),1)}
         if(H.size<k0||(H.size===k0&&N(uv)<N(old.uv))){X[i]=cand;accepted++}
         else for(let y of Y){change(label(cand,y),-1);change(label(old,y),1)}
       }
       let after=evalConfig(A,B,ps,P,limit);check(after.K===H.size&&after.K<=before.K,"optimized");
       rows.push({mode,initial,final:{A:A.map(x=>({tag:x.tag,uv:x.uv})),B:B.map(x=>({tag:x.tag,uv:x.uv})),stats:after},accepted,eligible})
     }
     results.push({ps,P,factors,n,limit,pool:C.length,rows})
   }
 }
 return results
}
console.log(JSON.stringify(experiment(),null,2));
