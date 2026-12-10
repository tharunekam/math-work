const fs=require('node:fs');
function multibuffer(data,prior){
 const check=(b,s)=>{if(!b)throw Error(s)},N=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sub=([x,y],[u,v])=>[x-u,y-v],gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const certs=prior.slice(0,3).map(x=>x.cert),out=[];
 function run(b,idxs){const c=data.find(x=>x.common&&x.b===b),t=2**b,H=Array.from({length:t},(_,h)=>c.T.reduce((z,v,j)=>mul(z,[1n,BigInt(v)*(h>>j&1?-1n:1n)]),[1n,0n])),A=[];
 for(let h=0;h<t;h++){A.push(mul(H[h],H[0]));for(let k=1;k<t;k++)A.push(mul(H[h],sub(H[k],H[0])))}
 const cs=idxs.map(i=>certs[i]),ps=cs.map(x=>BigInt(x.p)),Deltas=cs.map(x=>x.delta.map(BigInt)),S=ps.reduce((x,y)=>x*y,1n),m=2**ps.length,n0=A.length;check(new Set(ps).size===ps.length&&ps.every((p,j)=>N(Deltas[j])===p&&A.every(a=>N(a)<p)),"buffer hypotheses");
 const factors=Array.from({length:m},(_,i)=>Deltas.reduce((z,[x,y],j)=>mul(z,[x,i>>j&1?-y:y]),[1n,0n])),D=factors.flatMap(z=>A.map(a=>mul(z,a))),keys=new Set(D.map(a=>a.join(",")));check(keys.size===D.length&&D.every(([x,y])=>!keys.has([-x,-y].join(","))),"disjoint");
 let G=0n,primeChecks=0,rows=0,minCrossRow=n0,maxCrossFiber=0;const spectra=Array.from({length:m},()=>new Set()),all=new Set(),fixed=new Set();
 for(let i=0;i<D.length;i++)for(let k=0;k<m;k++){const row=new Map();for(let j=k*n0;j<(k+1)*n0;j++){const [x,y]=D[i],[u,v]=D[j],d=(x+u)**2n+(y+v)**2n,mask=Math.floor(i/n0)^k;check(d>0n,"positive");G=gcd(G,d);spectra[mask].add(d);all.add(d);row.set(d,(row.get(d)||0)+1);if(i===0)fixed.add(d);for(let q=0;q<ps.length;q++){check((d%ps[q]!==0n)===Boolean(mask>>q&1),"fingerprint");primeChecks++}}if(k!==Math.floor(i/n0)){minCrossRow=Math.min(minCrossRow,row.size);for(const v of row.values())maxCrossFiber=Math.max(maxCrossFiber,v);rows++}}
 check(G===1n&&spectra.reduce((n,s)=>n+s.size,0)===all.size&&spectra[0].size===c.stats.K,"palette partition");
 const X=S*BigInt(c.stats.X);return {b,buffers:idxs,n:D.length,K:all.size,fingerprintK:spectra.map(s=>s.size),sameCopyK:spectra[0].size,fixedPinK:fixed.size,minCrossRow,maxCrossFiber,allCrossRows:rows,bufferPrimeChecks:primeChecks,lowerBoundIfInjective:(m-1)*n0+c.stats.K,actualLowerBoundFromRow:(m-1)*minCrossRow+c.stats.K,primitive:G,subperiod:X<(BigInt(c.Q)*S)**2n}
 }
 for(let b=1;b<=4;b++)out.push(run(b,[Math.min(b,3)-1]));
 out.push(run(1,[0,1]),run(1,[0,1,2]),run(2,[1,2]));return out;
}
console.log(JSON.stringify(multibuffer(JSON.parse(fs.readFileSync('coupled-chords.json','utf8')),JSON.parse(fs.readFileSync('conjugate-lift.json','utf8'))),(_,v)=>typeof v==='bigint'?v.toString():v,2));
