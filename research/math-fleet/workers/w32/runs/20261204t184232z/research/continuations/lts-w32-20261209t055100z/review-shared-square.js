function replay(data){
 const P=data.primes.map(BigInt),q=BigInt(data.q),G=data.factors.map(v=>v.map(BigInt));
 const norm=([x,y])=>x*x+y*y, sub=(x,y)=>[x[0]-y[0],x[1]-y[1]], mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], key=z=>z.join(",");
 const divide=([x,y],[a,b])=>{const D=a*a+b*b,u=x*a+y*b,v=y*a-x*b;if(u%D||v%D)return null;return [u/D,v/D]};
 const die=(cond,msg)=>{if(!cond)throw Error(msg)}, prod=xs=>xs.reduce((x,y)=>x*y,1n), gcd=(a,b)=>b===0n?a:gcd(b,a%b);
 const ideal=slots=>slots.reduce((g,c,i)=>mul(g,c===2?[P[i],0n]:[G[i][0],c===0?G[i][1]:-G[i][1]]),[1n,0n]);
 const classify=z=>P.map((p,i)=>{const one=divide(z,G[i])!==null,other=divide(z,[G[i][0],-G[i][1]])!==null;die(one||other,"not norm-congruent");return one&&other?2:one?0:1});
 const maxD=zs=>{let m=0n;for(const z of zs)for(const w of zs){let d=norm(sub(z,w));if(d>m)m=d}return m};
 const exactBound=(count,L,D,v=1n)=>{let x=(BigInt(count)-v)*L-v*D;return x<=0n||x*x<=4n*v*v*L*D};
 const facts=new Map();const r2small=m=>{let n=Number(m);if(facts.has(n))return facts.get(n);let r=0;for(let x=-Math.floor(Math.sqrt(n));x*x<=n;x++){let yy=n-x*x,y=Math.floor(Math.sqrt(yy));if(y*y===yy)r+=y===0?1:2}facts.set(n,r);return r};
 die(prod(P)===q,"q");for(let i=0;i<P.length;i++){die(norm(G[i])===P[i],"split norm");for(let t=2n;t*t<=P[i];t++)die(P[i]%t!==0n,"prime")}
 let results=[],pairs=0,vectorChecks=0,typedChecks=0,normalizedChecks=0,smallR2Checks=0,cosetChecks=0,sourceMaskChecks=0,strictSharedGainLabels=0;
 for(const r of data.results){
 const build=(arr,side)=>{let groups=new Map(),seen=new Set();for(const a of arr){let z=a.z.map(BigInt),s=classify(z);die(s.join()===a.slots.join(),"slots");die((z[0]+z[1]-BigInt(side))%2n===0n,"parity");die(!seen.has(key(z)),"dup");seen.add(key(z));let full=prod(P.filter((p,i)=>s[i]===2));die(full===BigInt(a.Z),"Z");if(!groups.has(a.t))groups.set(a.t,{slots:s,Z:full,points:[],g:ideal(s)});groups.get(a.t).points.push(z);sourceMaskChecks++}for(const t of groups.values()){die(t.points.length===r.quota,"quota");die(norm(t.g)===q*t.Z,"ideal norm");for(const z of t.points)die(divide(z,t.g)!==null,"type ideal");t.D=maxD(t.points)}return {groups,seen}};
 let A=build(r.A,0),B=build(r.B,1);die(A.seen.size===r.n&&B.seen.size===r.n,"sizes");for(const z of A.seen)die(!B.seen.has(z),"disjoint");
 let K=new Set(),Gcd=0n,sharedBoth=0,coverage=0,low=0,conflicts=new Set(),pins=new Map(),reversePins=new Map(),maxTyped=0,typedLabels=0,Jhist=new Map(),maxR2Arg=0n,strict=0,smallCount=0,V=0,T=1n;
 for(const t of [...A.groups.values(),...B.groups.values()])for(const z of t.points){let N=norm(z);die(N%q===0n,"norm");if(N/q>T)T=N/q}
 die(T===BigInt(r.T),"budget");
 for(const s of A.groups.values())for(const t of B.groups.values()){
 let J=1n,U=1n,e=1n,g=[1n,0n],l=[1n,0n];for(let i=0;i<6;i++){let c=s.slots[i],d=t.slots[i],p=P[i];if(c===2&&d===2)J*=p;if(c===2||d===2)U*=p;if(c!==2&&d!==2&&c!==d)e*=p;for(let j=0;j<2;j++){let x=(c===2||c===j),y=(d===2||d===j),f=j===0?G[i]:[G[i][0],-G[i][1]];if(x&&y)g=mul(g,f);if(x||y)l=mul(l,f)}}
 die(norm(g)===q*J/e&&norm(l)===q*e*U&&J*U===s.Z*t.Z,"gcd/lcm norm");
 let L=norm(l),D=s.D<t.D?s.D:t.D,labels=new Map(),vecs=new Map();
 for(const a of s.points)for(const b of t.points){
 let d=sub(a,b),k=norm(d),w=divide(d,g);die(w!==null,"gcd ideal");die(norm(w)*norm(g)===k,"normalized norm");let h=k*e/q;die(k*e%q===0n&&h%J===0n&&norm(w)===h/J,"label normalization");die(q/gcd(q,k)===e,"decode");normalizedChecks++;
 K.add(String(k));Gcd=gcd(Gcd,k);conflicts.add(String(e));pairs++;
 if([P.slice(0,3),P.slice(3)].every(bl=>bl.some(p=>J%p===0n)))sharedBoth++;
 if([P.slice(0,3),P.slice(3)].every(bl=>bl.some(p=>k%p===0n)))coverage++;
 if(e*U<=T)low++;
 for(const [map,z] of [[pins,a],[reversePins,b]]){let zk=key(z);if(!map.has(zk))map.set(zk,new Map());let row=map.get(zk);row.set(String(k),(row.get(String(k))||0)+1)}
 let vk=key(w);if(!vecs.has(vk))vecs.set(vk,{first:a,firstB:b,count:0,k});let v=vecs.get(vk);die(v.k===k,"normalization injectivity");die(divide(sub(a,v.first),l)!==null,"coset first");die(divide(sub(b,v.firstB),l)!==null,"coset second");cosetChecks+=2;v.count++;
 if(!labels.has(k))labels.set(k,{m:0,ws:new Set(),h});let lab=labels.get(k);lab.m++;lab.ws.add(vk);
 }
 for(const v of vecs.values()){die(exactBound(v.count,L,D),"diameter capacity");die(exactBound(v.count,L,4n*q*T),"disk capacity");vectorChecks++;V++}
 for(const [k,lab] of labels){let m=lab.h/J;die(m>0n,"positive");if(m>maxR2Arg)maxR2Arg=m;die(exactBound(lab.m,L,D,BigInt(lab.ws.size)),"label diameter");
 if(m<=100000n){let rr=r2small(m);die(rr>=lab.ws.size,"actual normalized reps");die(exactBound(lab.m,L,D,BigInt(rr)),"r2 capacity");smallR2Checks++;smallCount++;if(J>1n&&lab.h<=100000n&&r2small(lab.h)>rr){strictSharedGainLabels++;strict++}}
 typedChecks++;typedLabels++;maxTyped=Math.max(maxTyped,lab.m);
 }
 let jkey=String(J);Jhist.set(jkey,(Jhist.get(jkey)||0)+s.points.length*t.points.length)
 }
 let minPin=Math.min(...Array.from(pins.values(),m=>m.size)),maxFiber=0,maxFiberB=0,minPinB=Math.min(...Array.from(reversePins.values(),m=>m.size));for(const row of pins.values())for(const m of row.values())maxFiber=Math.max(maxFiber,m);for(const row of reversePins.values())for(const m of row.values())maxFiberB=Math.max(maxFiberB,m);
 for(const [a,b,msg] of [[K.size,r.K,"K"],[String(Gcd),r.gcd,"gcd"],[sharedBoth,r.sharedBoth,"shared"],[coverage,r.coverage,"coverage"],[low,r.low,"low"],[typedLabels,r.typedLabels,"typed"],[maxTyped,r.maxTyped,"maxTyped"],[conflicts.size,r.conflictClasses,"classes"],[minPin,r.minPin,"minPin"],[maxFiber,r.maxFiber,"maxFiber"]])die(a===b,msg);
 results.push({mode:r.mode,n:r.n,K:K.size,gcd:String(Gcd),sharedBoth,coverage,low,typedLabels,maxTyped,uniqueTypedVectors:V,conflictClasses:conflicts.size,minPin,maxFiber,minPinB,maxFiberB,sharedProductClasses:Jhist.size,maxR2Arg:String(maxR2Arg),smallR2Checks:smallCount,strictSharedGainLabels:strict})
 }
 return {results,pairs,vectorChecks,typedChecks,normalizedChecks,smallR2Checks,cosetChecks,sourceMaskChecks,strictSharedGainLabels,smallR2Cache:facts.size}
}
const fs=require('fs'); console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));
