"use strict";
function check(){
 const C={donors:0,donorTripleWords:0,uniformCases:0,nonuniformCases:0,groupCases:0,matrixCases:0,nearComparisons:0,rankChecks:0,trialVectors:0,largestFibres:0,fibreTrials:0,strictOrderChecks:0,tripleOrderChecks:0,nearEqualityChecks:0,capacityChecks:0,distinctSetChecks:0,positiveRankDeficits:0,nontrivialFibres:0,positiveSmallGaps:0,modularRankChecks:0};
 const ok=(b,m)=>{if(!b)throw Error(m)};
 let seed=90471;const rnd=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return (seed>>>8)%n};
 const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let r=a%b;a=b;b=r}return a};
 function rank(rows,d){
   let a=rows.map(x=>x.map(BigInt)),r=0;
   for(let j=0;j<d&&r<a.length;j++){let i=r;while(i<a.length&&a[i][j]===0n)i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];
     for(i=r+1;i<a.length;i++)if(a[i][j]!==0n){let p=a[r][j],q=a[i][j];a[i]=a[i].map((x,k)=>p*x-q*a[r][k]);let g=a[i].reduce(gcd,0n);if(g>1n)a[i]=a[i].map(x=>x/g)}r++
   }return r
 }
 // independent implementation using determinant-free elimination over a finite field
 function modRank(rows,d,p){let a=rows.map(x=>x.map(y=>((y%p)+p)%p)),r=0;for(let j=0;j<d&&r<a.length;j++){let i=r;while(i<a.length&&!a[i][j])i++;if(i===a.length)continue;[a[r],a[i]]=[a[i],a[r]];let v=1;while((v*a[r][j])%p!==1)v++;a[r]=a[r].map(x=>x*v%p);for(i=r+1;i<a.length;i++)if(a[i][j]){let q=a[i][j];a[i]=a[i].map((x,k)=>((x-q*a[r][k])%p+p)%p)}r++}return r}
 const basis=(rows,d)=>{let b=[];for(const row of rows)if(rank([...b,row],d)>b.length)b.push(row);return b};
 const dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
 const key=x=>x.join(",");
 const words=n=>{let out=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++)for(let k=j;k<n;k++){let v=Array(n).fill(0);v[i]++;v[j]++;v[k]++;out.push(v)}return out};
 const b3=a=>{let t=words(a.length).map(w=>dot(w,a));return new Set(t).size===t.length};
 const grid=H=>H.reduce((a,h)=>a.flatMap(v=>Array.from({length:h+1},(_,i)=>[...v,i])),[[]]);
 function makeRow(n,mode){if(mode===0)return Array.from({length:n},(_,i)=>4**i);if(mode===1)return Array.from({length:n},(_,i)=>100*4**i);
   let a=[0];while(a.length<n){let x=a[a.length-1]+1+rnd(5);while(!b3([...a,x]))x++;a.push(x)}return a
 }
 function runCase(a,V,H,nonuniform,kind){
   let n=a.length,d=H.length,ws=words(n),old=ws.map(w=>dot(w,a));ok(new Set(old).size===old.length,"B3 donor");
   let B=Math.max(1,...V.map(v=>v.reduce((a,b)=>a+Math.abs(b),0))),Hmax=Math.max(...H),rows=[],near=[];
   if(Hmax&&a.some((x,i)=>i>0&&x-a[i-1]<=2*B*Hmax))C.positiveSmallGaps++;
   for(let i=0;i<ws.length;i++)for(let j=i+1;j<ws.length;j++){
     let c=ws[i].map((x,k)=>x-ws[j][k]),v=Array.from({length:d},(_,l)=>c.reduce((s,x,k)=>s+x*V[k][l],0));
     let threshold=nonuniform?v.reduce((s,x,k)=>s+Math.abs(x)*H[k],0):6*B*Hmax;
     let gap=old[i]-old[j];ok(gap!==0,"nonzero gap");if(Math.abs(gap)<=threshold){rows.push(v);near.push([i,j]);C.nearComparisons++}
   }
   // Remove duplicates and zero rows for the rational basis computation, retain all near pairs for verification.
   rows=[...new Map(rows.map(v=>[key(v),v])).values()].filter(v=>v.some(Boolean));
   let W=basis(rows,d),r=W.length,s=rank(V,d);ok(r===rank(rows,d)&&r<=s,"rank");C.rankChecks++;
   for(let p of [2,3,5,7,101]){ok(modRank(rows,d,p)<=r,"mod rank cannot exceed rational");C.modularRankChecks++}
   let P=grid(H),fibs=new Map;
   for(const z of P){let k=key(W.map(w=>dot(w,z)));if(!fibs.has(k))fibs.set(k,[]);fibs.get(k).push(z);C.trialVectors++}
   let cap=W.reduce((a,w)=>a*BigInt(1+w.reduce((t,x,i)=>t+Math.abs(x)*H[i],0)),1n);
   ok(BigInt(fibs.size)<=cap,"basis palette");
   let F=[...fibs.values()].reduce((a,b)=>a.length>=b.length?a:b,[]);
   ok(BigInt(F.length)*cap>=BigInt(P.length),"largest fibre");C.capacityChecks+=2;C.largestFibres++;
   if(F.length>1)C.nontrivialFibres++;if(r<s-1)C.positiveRankDeficits++;
   let z0=F[0],seen=new Map,ordered=old.map((_,i)=>i).sort((i,j)=>old[i]-old[j]);
   for(let z of F){
     let delta=z.map((x,i)=>x-z0[i]),a1=a.map((x,i)=>x+dot(V[i],delta)),t1=ws.map(w=>dot(w,a1));
     ok(a1.every((v,i)=>!i||a1[i-1]<v),"site order");C.strictOrderChecks+=n-1;
     for(let i=1;i<ordered.length;i++){ok(t1[ordered[i-1]]<t1[ordered[i]],"triple order");C.tripleOrderChecks++}
     for(const [i,j] of near){ok(t1[i]-t1[j]===old[i]-old[j],"near exact");C.nearEqualityChecks++}
     let k=key(a1);seen.set(k,(seen.get(k)||0)+1);C.fibreTrials++
   }
   if(H.every(h=>h===Hmax)){
     let bound=BigInt(Hmax+1)**BigInt(d-s);
     for(const v of seen.values()){ok(BigInt(v)<=bound,"site map fibre");C.distinctSetChecks++}
     ok(BigInt(seen.size)*bound>=BigInt(F.length),"word count");C.capacityChecks++
   }
   if(nonuniform&&V.every((row,i)=>row.every((v,j)=>v===+(i===j)))){ok(seen.size===F.length,"identity injective nonuniform");C.distinctSetChecks++}
   C[kind]++;
 }
 for(let iter=0;iter<48;iter++){
   let n=3+rnd(4),a=makeRow(n,iter%4===0?1:iter%4===1?0:2);ok(b3(a),"donor");C.donors++;C.donorTripleWords+=words(n).length;
   let I=Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
   runCase(a,I,Array(n).fill(1+iter%2),false,"uniformCases");
   runCase(a,I,Array.from({length:n},()=>rnd(3)),true,"nonuniformCases");
   let d=1+rnd(n),g=Array.from({length:n},(_,i)=>i<d?i:rnd(d));
   let V=Array.from({length:n},(_,i)=>Array.from({length:d},(_,j)=>+(g[i]===j)));
   runCase(a,V,Array(d).fill(2),false,"groupCases");
   let d2=2+rnd(2),U=Array.from({length:n},()=>Array.from({length:d2},()=>rnd(3)-1));
   runCase(a,U,Array(d2).fill(2),false,"matrixCases")
 }
 ok(C.positiveRankDeficits>0&&C.nontrivialFibres>0&&C.positiveSmallGaps>0&&C.nearEqualityChecks>0,"nonvacuous");
 return C
}
if (typeof console !== 'undefined') console.log(JSON.stringify(check(), null, 2));
