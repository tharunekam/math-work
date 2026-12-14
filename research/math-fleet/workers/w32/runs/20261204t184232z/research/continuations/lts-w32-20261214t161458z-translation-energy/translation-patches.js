// Research-only. Exact complete cross-palette replay, no third-party packages.
function experiment(){
 const N=(x,y)=>x*x-x*y+y*y, N2=(x,y)=>((2n*x-y)**2n+3n*y*y)/4n;
 const add=(a,b)=>a.map((x,i)=>x+b[i]), sub=(a,b)=>a.map((x,i)=>x-b[i]), mul=(a,k)=>a.map(x=>x*k), key=a=>a.join(',');
 const abs=x=>x<0n?-x:x, mod=(x,p)=>(x%p+p)%p, gcd=(x,y)=>y?gcd(y,x%y):abs(x);
 function ceilSqrt(x){let a=0n,b=1n;while(b*b<x)b*=2n;while(a+1n<b){let c=(a+b)/2n;if(c*c>=x)b=c;else a=c}return x===0n?0n:b}
 function anchor(ps){let a=[0n,0n], M=1n;for(let p of ps){let rr=0n;while(mod(rr*rr+rr+1n,p)!==0n)rr++;let ss=mod(-1n-rr,p);let y=0n;while(mod((ss-rr)*y,p)!==mod(-2n,p))y++;let x=mod(-rr*y,p);for(let i=0;i<2;i++){let z=i?y:x;let h=0n;while(mod(a[i]+M*h,p)!==z)h++;a[i]+=M*h}M*=p;}return a.map(x=>x>M/2n?x-M:x)}
 const cases=[], totals={edges:0,independentReplayEdges:0,labelGraphs:0,graphsWithAtLeast3Vectors:0,strictBoundaryCaps:0,polynomialChecks:0,largeQFingerprintPairs:0,activePrimitiveCases:0};
 for(const pp of [[7],[13],[7,13],[7,13,109],[7,13,109,2413]]){
  let ps=pp.map(BigInt),q=ps.reduce((a,b)=>a*b,1n), a=anchor(ps);
  let v=[2n-q*q,-q*q+3n*q],u=[2n*q*q-q,q*q-2n*q],w=[2n*q*q-2n*q,q*q-4n*q],L=N(...v);
  for(let t of [2,3,5,8,12])for(let mode of ['square','hex']){
   let ij=[];for(let i=-t;i<=t;i++)for(let j=-t;j<=t;j++)ij.push([i,j]);
   if(mode==='square')ij=ij.filter(([i,j])=>i>=0&&j>=0&&i<t&&j<t);else ij.sort((a,b)=>Math.max(Math.abs(a[0]),Math.abs(a[1]),Math.abs(a[0]+a[1]))-Math.max(Math.abs(b[0]),Math.abs(b[1]),Math.abs(b[0]+b[1]))||a[0]-b[0]||a[1]-b[1]),ij=ij.slice(0,t*t);
   let pts=ij.map(([i,j])=>add(a,add(mul(u,BigInt(i)),mul(w,BigInt(j)))));
   let A=pts,B=pts.map(z=>add(z,v));
   for(let aug of [false,true]){
    let AA=aug?A.concat([[0n,0n],[q,0n],[0n,q]]):A, BB=aug?B.concat([[2n*q,0n],[0n,2n*q],[q,q]]):B;
    const all=new Set(AA.concat(BB).map(key));if(all.size!==AA.length+BB.length)throw Error('overlap');
    let labels=new Map(), replay=new Set(), g=0n, act=ps.map(()=>0), R2=0n, pin=new Map();
    for(let z of AA.concat(BB))if(N(...z)>R2)R2=N(...z);
    for(let x of AA)for(let y of BB){let d=sub(y,x),l=N(...d),l2=N2(...d);if(l!==l2||l<=0n)throw Error('norm');replay.add(l);g=gcd(g,l);ps.forEach((p,i)=>{if(l%p===0n)act[i]++});if(!labels.has(l))labels.set(l,{E:0n,ds:new Set(),as:new Set(),bs:new Set()});let h=labels.get(l);h.E++;h.ds.add(key(d));h.as.add(key(x));h.bs.add(key(y));}
    if(replay.size!==labels.size)throw Error('replay');
    let sharp=0,best=0,local3=0;
    for(let [l,h] of labels){let k=BigInt(h.ds.size),m=BigInt(h.as.size),n=BigInt(h.bs.size),M=m>n?m:n,min=m<n?m:n;
     if(k>=3n){let d=ceilSqrt(k*k*M), c=(k*(m+n)-d)/2n, base=k*min;if(h.E>c||h.E>base)throw Error('boundary');if(c<base){sharp++;best=Math.max(best,Number(base-c))}local3++}
    }
    let fp=new Map(), ds=new Set(), labelCount=new Set(), M=0;
    if(!aug)for(let [i,j] of ij)for(let [i2,j2] of ij){let di=i2-i,dj=j2-j,k=di+','+dj;if(ds.has(k))continue;ds.add(k);M=Math.max(M,Math.abs(di),Math.abs(dj));let s=BigInt(di+dj),tt=BigInt(di+2*dj),C=s*(s-1n),D=-tt*(s-1n),F=tt*tt-3n*tt+2n*s, z=add(v,add(mul(u,BigInt(di)),mul(w,BigInt(dj)))),l=N(...z);
      if(l!==L+3n*q*q*(q*q*C+q*D+F))throw Error('poly');labelCount.add(l);let fk=[C,D,F].join(',');fp.set(fk,(fp.get(fk)||0)+1);totals.polynomialChecks++;}
    if(!aug){if(labelCount.size!==labels.size||Math.max(...fp.values())>3)throw Error('fingerprint');if(q>50n*BigInt(M*M)){if(fp.size!==labels.size)throw Error('large q separation');totals.largeQFingerprintPairs+=ds.size;}}
    let h=labels.get(L), row={primes:pp,q:q.toString(),t,mode,aug,n:AA.length,K:labels.size,R2:R2.toString(),gcd:g.toString(),activeCounts:act,distinguishedLabel:L.toString(),distinguishedEdges:Number(h?.E||0n),distinguishedVectors:h?.ds.size||0,boundaryStrict:sharp,boundaryMaxImprovement:best,graphsWithAtLeast3Vectors:local3,differenceWords:ds.size,fingerprints:fp.size,largeQ:aug?null:q>50n*BigInt(M*M)};
    if(t===3&&mode==='square'&&aug&&pp.length===3){row.A=AA.map(z=>z.map(String));row.B=BB.map(z=>z.map(String))}
    cases.push(row);totals.edges+=AA.length*BB.length;totals.independentReplayEdges+=AA.length*BB.length;totals.labelGraphs+=labels.size;totals.graphsWithAtLeast3Vectors+=local3;totals.strictBoundaryCaps+=sharp;totals.activePrimitiveCases+=+(g===1n&&act.every(x=>x>0&&x<AA.length*BB.length));
   }
  }
 }
 return {classification:'RESEARCH_ONLY',totals,cases}
}
if(typeof module!=='undefined')module.exports=experiment;
if(typeof require!=='undefined'&&typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(experiment(),null,2));
