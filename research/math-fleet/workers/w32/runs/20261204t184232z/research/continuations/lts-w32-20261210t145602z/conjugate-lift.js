const fs=require('node:fs');
function conjugateLift(data,old){
 const check=(b,s)=>{if(!b)throw Error(s)},N=([a,b])=>a*a+b*b,add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const H=(T,h)=>T.reduce((z,v,j)=>mul(z,[1n,BigInt(v)*(h>>j&1?-1n:1n)]),[1n,0n]);
 const out=[];
 for(const c of data.filter(x=>x.common)){const t=2**c.b,hs=Array.from({length:t},(_,h)=>H(c.T,h)),A=[],types=[];for(let h=0;h<t;h++){A.push(mul(hs[h],hs[0]));types.push({h,k:0});for(let k=1;k<t;k++){A.push(mul(hs[h],sub(hs[k],hs[0])));types.push({h,k})}}
 const prior=old.find(x=>x.common&&x.b===c.b),cert=prior.cert,s=BigInt(cert.p),delta=cert.delta.map(BigInt),dc=[delta[0],-delta[1]],ps=c.ps.map(BigInt),Q=BigInt(c.Q),L=BigInt(c.L)*s,n0=A.length;
 check(N(delta)===s&&A.every(a=>N(a)<s),"buffer larger than all base point norms");
 const D=A.map(a=>mul(delta,a)).concat(A.map(a=>mul(dc,a))),tp=types.concat(types),keys=new Set(D.map(a=>a.join(",")));check(keys.size===D.length&&D.every(([x,y])=>!keys.has([-x,-y].join(","))),"disjoint");
 const pal=new Set(),cats=[new Set(),new Set(),new Set()],same=new Set(),mixed=new Set();let X=0n,G=0n,unitPairs=0,primeChecks=0,shared=0,maxFiber=0,sUnitEdges=0;
 for(let i=0;i<D.length;i++){if(N(D[i])>X)X=N(D[i]);const row=new Map();for(let j=0;j<D.length;j++){const z=add(D[i],D[j]),d=N(z);check(d>0n,"positive");G=gcd(G,d);pal.add(d);cats[Number(tp[i].k!==0)+Number(tp[j].k!==0)].add(d);row.set(d,(row.get(d)||0)+1);if(d===L)shared++;const sameCopy=(i<n0)===(j<n0);(sameCopy?same:mixed).add(d);check((d%s===0n)===sameCopy,"active buffer exact split");if(d%s!==0n)sUnitEdges++;let unit=true;for(let q=0;q<ps.length;q++){const p=ps[q],bit=1<<Math.floor(q/2),loc=a=>a.k===0?(a.h&bit?0:1):a.k&bit?(a.h&bit?-1:1):0;check((d%p!==0n)===(loc(tp[i])*loc(tp[j])===-1),"target axis");if(d%p===0n)unit=false;primeChecks++}if(unit)unitPairs++}for(const v of row.values())maxFiber=Math.max(maxFiber,v)}
 check(G===1n&&same.size===c.stats.K&&X===s*BigInt(c.stats.X)&&X<(Q*s)**2n&&X<=BigInt(prior.lift.X)&&unitPairs===4*(t+2)&&shared>=4*t*(t-1),"lift summary");
 out.push({b:c.b,n:D.length,K:pal.size,additive_K:prior.lift.K,sameCopyK:same.size,crossCopyK:mixed.size,cats:cats.map(x=>x.size),gcd:G,X,subperiod:true,shared,maxFiber,unitPairs,primeChecks,sUnitEdges,cert})
 }
 return out;
}
console.log(JSON.stringify(conjugateLift(JSON.parse(fs.readFileSync('coupled-chords.json','utf8')),JSON.parse(fs.readFileSync('replay.json','utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
