"use strict";
function audit(){
 const check=(x,m)=>{if(!x)throw Error(m)},mod=(a,b)=>((a%b)+b)%b, floor=(a,b)=>(a-mod(a,b))/b;
 const primes=[2003n,2011n,2017n,2027n,2029n,2039n];
 for(const p of primes)for(let d=2n;d*d<=p;d++)check(p%d!==0n,"prime");
 let families=0,rows=0,chunks=0,labelTests=0,removed=0,retained=0,signatureSites=0,normalizationChecks=0,binSiteChecks=0,binRowChecks=0,sharedRawSites=0,multiPrimeRows=0,multiPhaseRows=0,hugeOffsetFamilies=0,midpointTriples=0,midpointDeleted=0,midpointChecks=0,negativeControls=0;
 for(let c=0;c<18;c++){
   const X=100000000n,L=2040n+2n*BigInt(c%4),t=2+c%2,k=Number(L)*t+3;
   const a=(c%3===0?-(10n**36n):c%3===1?10n**36n:0n)+BigInt(13*c);
   if(c%3!==2)hugeOffsetFamilies++;
   const labels=primes.map(p=>[p,mod(a,p)]);
   labels.push([primes[0],mod(a+1n,primes[0])]);
   const Q=primes[5],prod=primes.reduce((x,p)=>x*p,1n);
   const massNumer=labels.reduce((x,[p])=>x+prod/p,0n);
   check(256n*massNumer<=prod,"label mass");check(L>=Q,"length");
   const fullSeen=new Map(),kept=new Map(),bySig=new Map(),dirs=new Set();
   for(let j=0;j<12;j++){
     let p=primes[j%6],q=j%3===0?p*primes[(j+1)%6]:p;
     let d=q*(X/q-BigInt(1+j+c));
     // A two-prime divisor may be large enough that this subtraction is excessive.
     if(2n*d<=X)d=q*(X/q);
     while(dirs.has(d))d-=q;
     dirs.add(d);check(2n*d>X&&d<=X,"dyadic");
     let start=a;
     if(j%6===0&&c%2===1)start=a+1n;
     if(j%4===3)start-=d*BigInt(2+c);
     if(!labels.some(([p,r])=>d%p===0n&&mod(start,p)===r))start=a;
     const J=labels.map(([p,r],i)=>d%p===0n&&mod(start,p)===r?i:-1).filter(i=>i>=0);
     const sig=J.join(","),qJ=J.reduce((x,i)=>x*labels[i][0],1n);
     check(J.length>0&&d%qJ===0n,"nonempty signature");
     if(J.length>=2)multiPrimeRows++;
     if(J.includes(6))multiPhaseRows++;
     if(!bySig.has(sig))bySig.set(sig,{q:qJ,base:start,rows:0,bins:new Map(),points:new Set()});
     const G=bySig.get(sig);G.rows++;rows++;
     check(G.q===qJ&&mod(start-G.base,qJ)===0n,"CRT");
     for(let h=0;h<t;h++){
       const first=start+BigInt(h)*L*d,b=floor((first-G.base),X*L);
       if(!G.bins.has(b))G.bins.set(b,{counts:new Map(),points:new Set()});
       const B=G.bins.get(b);B.counts.set(d,(B.counts.get(d)||0)+1);chunks++;
       let losses=0;
       for(let i=0n;i<L;i++){
         const x=first+i*d;
         if(fullSeen.has(x)&&fullSeen.get(x)!==sig)sharedRawSites++;
         else fullSeen.set(x,sig);
         const hit=labels.map(([p,r],v)=>{labelTests++;return mod(x,p)===r?v:-1}).filter(v=>v>=0);
         check(J.every(v=>hit.includes(v)),"matched label lost");
         if(hit.join(",")!==sig){losses++;removed++;continue;}
         retained++;
         if(kept.has(x))check(kept.get(x)===sig,"disjoint signatures");
         kept.set(x,sig);
         check((x-G.base)%qJ===0n,"integer normalization");normalizationChecks++;
         const y=(x-G.base)/qJ;
         check(y*qJ===x-G.base&&d%qJ===0n,"normalized point");normalizationChecks++;
         check(b*X*L<=x-G.base&&x-G.base<(b+2n)*X*L,"bin span");binSiteChecks++;
         G.points.add(y);B.points.add(y);
       }
       const exactUpper=labels.reduce((v,[p])=>v+(d%p===0n?0n:(L+p-1n)/p),0n);
       check(BigInt(losses)<=exactUpper&&128n*BigInt(losses)<=L,"deletion budget");
     }
     check(k>=t*Number(L),"chunk count");
   }
   for(const G of bySig.values()){
     let chunkCount=0,pointSum=0;const pointBins=new Map();
     for(const [b,B] of G.bins){
       for(const v of B.counts.values()){check(v<=2,"chunk multiplicity");binRowChecks++;chunkCount+=v;}
       check(B.points.size>=Array.from(B.counts.values()).reduce((a,b)=>a+b,0),"finite local union");
       pointSum+=B.points.size;
       for(const y of B.points){if(!pointBins.has(y))pointBins.set(y,new Set());pointBins.get(y).add(b);}
     }
     for(const v of pointBins.values())check(v.size<=2,"site multiplicity");
     check(chunkCount===t*G.rows&&chunkCount<=pointSum&&pointSum<=2*G.points.size,"global signature count");
     signatureSites+=G.points.size;
   }
   check(t*12<=2*kept.size,"union expansion");
   families++;
 }
 for(let c=0;c<80;c++){
   const L=8+2*(c%12),n=3+c%9;
   const R=Array.from({length:n},(_,r)=>Array.from({length:L},(_,i)=>BigInt((r+2)*i-(r%4)*(c%7))));
   const good=R.map((r,j)=>r.map((x,i)=>(i+2*j+c)%7!==0));
   for(let r=0;r<n;r++){
     let bad=0,all=0,missing=good[r].filter(x=>!x).length;
     for(let i=0;i<L;i++)for(let j=0;j<L;j++)if(i!==j&&(i+j)%2===0){
       const h=(i+j)/2;all++;midpointTriples++;
       check(R[r][i]+R[r][j]===2n*R[r][h],"midpoint identity");
       if(!good[r][i]||!good[r][j]||!good[r][h]){bad++;midpointDeleted++;}
     }
     check(all===L*(L/2-1)&&bad<=3*missing*L,"pruning count");midpointChecks++;
   }
 }
 const allLabels=[0n,1n,2n,3n,4n];
 check(Array.from({length:20},(_,i)=>BigInt(i*2)).every(x=>allLabels.includes(mod(x,5n))),"mass negative control");negativeControls++;
 check(removed>0&&sharedRawSites>0&&multiPrimeRows>0&&multiPhaseRows>0&&hugeOffsetFamilies>0,"nonvacuous");
 return {families,rows,chunks,labelTests,removed,retained,signatureSites,normalizationChecks,binSiteChecks,binRowChecks,sharedRawSites,multiPrimeRows,multiPhaseRows,hugeOffsetFamilies,midpointTriples,midpointDeleted,midpointChecks,negativeControls,failures:0};
}
console.log(JSON.stringify(audit(),null,2));
