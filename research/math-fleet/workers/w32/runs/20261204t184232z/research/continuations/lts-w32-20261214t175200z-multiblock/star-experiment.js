function starExperiment(){
 const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),N=([x,y])=>x*x-x*y+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u-y*v],cj=([x,y])=>[x-y,-y],key=p=>p.join(","),units=[[1,0],[-1,0],[0,1],[0,-1],[1,1],[-1,-1]];
 const normdiff=(a,b)=>N([a[0]-b[0],a[1]-b[1]]);
 const check=(a,m)=>{if(!a)throw Error(m)};
 function gen(p){for(let x=1;x*x<=4*p;x++)for(let y=1;y*y<=4*p;y++)if(N([x,y])===p)return [x,y];throw Error("generator")}
 function prime(p){for(let d=2;d*d<=p;d++)if(p%d===0)return false;return p>1}
 const T=[0,3,5,9,17,33],S=[1,2,4,8,16,32];
 let seed=223661;function rnd(n){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return Math.floor(seed*n/4294967296)}
 const cases=[];
 for(let ps of [[7,13,19,31,103,1009],[7,13,19,37,109,2017],[7,13,19,43,313,10009]]){
   check(ps.every(p=>prime(p)&&p%3===1),"split primes");
   let P=ps.reduce((x,y)=>x*y,1),factors=ps.map(gen);
   let gamma=t=>factors.reduce((a,b,k)=>mul(a,(t>>k)&1?cj(b):b),[1,0]);
   let gam=Object.fromEntries([...T,...S].map(t=>[t,gamma(t)]));
   let Q=Math.ceil(Math.sqrt(ps[4]*ps[5])),ceil=Q+Math.max(100,Math.ceil(Q/3));
   let cap=Math.ceil(2*Math.sqrt(ceil));
   let pool=[],seen=new Set();
   for(let x=-cap;x<=cap;x++)for(let y=-cap;y<=cap;y++){let v=[x,y],z=N(v);if(z<=0||z>ceil||gcd(z,P*6)!==1)continue;let k=units.map(u=>key(mul(v,u))).sort()[0];if(!seen.has(k)){seen.add(k);pool.push(k.split(",").map(Number))}}
   pool.sort((a,b)=>N(a)-N(b)||a[0]-b[0]||a[1]-b[1]);
   const compact=pool.filter(v=>N(v)<=100),wide=pool.filter(v=>N(v)>=Q);
   function make(t,v){return {t,v,pts:units.map(u=>mul(mul(gam[t],v),u))}}
   function evalFull(A,B){
     let g=0,all=new Set(),part=new Map(),maxRadius=0,diam={},pairs=0;
     const points=A.flatMap(a=>a.pts).concat(B.flatMap(a=>a.pts));
     check(new Set(points.map(key)).size===points.length,"distinct");
     for(let p of points){let z=N(p);check(Number.isSafeInteger(z),"safe radius");maxRadius=Math.max(maxRadius,z)}
     check(BigInt(maxRadius)<BigInt(P)**2n,"subperiod");
     for(let a of A)for(let b of B)for(let x of a.pts)for(let y of b.pts){
       let L=normdiff(x,y),d=a.t^b.t;check(L>0&&Number.isSafeInteger(L),"safe");
       let expected=ps.reduce((z,p,k)=>z*((d>>k)&1?1:p),1);
       check(gcd(L,P)===expected,"support");
       all.add(L);if(!part.has(d))part.set(d,new Set());part.get(d).add(L);g=gcd(g,L);pairs++;
     }
     check(g===1,"primitive");
     for(let X of [A,B])for(let t of new Set(X.map(a=>a.t))){let pts=X.filter(a=>a.t===t).flatMap(a=>a.pts);let D=0;for(let x of pts)for(let y of pts)D=Math.max(D,normdiff(x,y));diam[t]=D}
     const escape=Object.values(diam).every(D=>BigInt(D)**2n>=BigInt(P)**2n*BigInt(ps[4])*BigInt(ps[5]));
     check([...part.values()].reduce((a,b)=>a+b.size,0)===all.size,"partition");
     return {K:all.size,pairs,maxRadius,diam,escape,wordCounts:Object.fromEntries([...part].map(([d,v])=>[d,v.size]))}
   }
   function build(q,mode){
     const C=mode==="compact"?compact:wide;
     // Use two coprime norms across the occupied tags to avoid a common wide-shell factor.
     let k0=0,k1=C.findIndex(v=>gcd(N(v),N(C[0]))===1);if(k1<0)throw Error("coprime");
     function one(tags,offset){return tags.flatMap((t,i)=>{
       let start=(i+offset)%2?k1:k0;const R=[C[start]];
       for(let j=0;R.length<q;j++)if(j!==start)R.push(C[j]);
       return R.map(v=>make(t,v))
     })}
     const A=one(T,0),B=one(S,1);
     const first=evalFull(A,B);if(mode==="wide")check(first.escape,"initial graph escape");
     const original={A:A.map(x=>({t:x.t,v:x.v})),B:B.map(x=>({t:x.t,v:x.v})),stats:first};
     let hist=new Map();
     function add(L,s){let c=(hist.get(L)||0)+s;check(c>=0,"hist");if(c)hist.set(L,c);else hist.delete(L)}
     function update(a,b,s){for(let x of a.pts)for(let y of b.pts)add(normdiff(x,y),s)}
     for(let a of A)for(let b of B)update(a,b,1);
     let accepted=0,eligible=0;
     for(let it=0;it<900;it++){
       let [X,Y]=rnd(2)?[A,B]:[B,A],i=rnd(X.length),old=X[i],v=C[rnd(C.length)];
       if(X.some(a=>a.t===old.t&&key(a.v)===key(v)))continue;
       let next=make(old.t,v),K0=hist.size;eligible++;
       for(let y of Y){update(old,y,-1);update(next,y,1)}
       let ok=hist.size<K0;
       if(ok){let g=0;for(let L of hist.keys()){g=gcd(g,L);if(g===1)break}ok=g===1}
       if(ok){X[i]=next;accepted++}else for(let y of Y){update(next,y,-1);update(old,y,1)}
     }
     const after=evalFull(A,B);check(after.K===hist.size&&after.K<=first.K,"K");if(mode==="wide")check(after.escape,"final graph escape");
     return {mode,original,final:{A:A.map(x=>({t:x.t,v:x.v})),B:B.map(x=>({t:x.t,v:x.v})),stats:after},accepted,eligible}
   }
   for(let q of [1,2,4])cases.push({ps,P,factors,n:36*q,Q,ceil,rows:["compact","wide"].map(mode=>build(q,mode))})
 }
 return cases
}
console.log(JSON.stringify(starExperiment(),null,2));
