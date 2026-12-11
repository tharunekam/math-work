const fs=require('node:fs');
function shiftedSearch(data){
 const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],cj=([a,b])=>[a,-b],N=([a,b])=>a*a+b*b,mod=(a,p)=>(a%p+p)%p,gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
 const inv=(a,p)=>{let x=1n,y=0n,b=p;while(b){let q=a/b;[a,b]=[b,a-q*b];[x,y]=[y,x-q*y]}if(a!==1n)throw Error("inverse");return mod(x,p)};
 const rows=data.filter(x=>x.constructed&&x.n<=64&&x.P.length<=4);
 let out=[];
 for(const row of rows){
   let F=row.F.map(x=>x.map(BigInt)),P=row.P.map(BigInt),Q=BigInt(row.Q),m=2**F.length,L=row.L,H=Number(row.H);
   const U=Array.from({length:m},(_,h)=>F.reduce((a,f,j)=>mul(a,h&(1<<j)?cj(f):f),[1n,0n])),rr=U.map(([a,b])=>mod(-b*inv(mod(a,Q),Q),Q));
   const shift=Array.from({length:m},(_,h)=>Array.from({length:H},(_,k)=>k).filter(k=>Array.from({length:L},(_,j)=>mul(U[h],[rr[h]+Q*BigInt(k+j+1),-1n])).every(z=>z.every(a=>a%Q===0n)&&gcd(N(z.map(a=>a/Q)),Q)===1n)));
   if(shift.some(x=>!x.length))throw Error("empty choices");
   function score(ks,details=false){
    const a=[],b=[];for(let h=0;h<m;h++)for(let j=1;j<=L;j++){let x=rr[h]+Q*BigInt(ks[h]+j);a.push({h,j,z:mul(U[h],[x,1n])});b.push({h,j,z:mul(U[h],[x,-1n])})}
    let labels=new Map(),local=new Set(),off=0,max=0,overlaps=0;
    for(const p of a)for(const q of b){
     const d=N([p.z[0]-q.z[0],p.z[1]-q.z[1]])/Q;
     if(p.h===q.h)local.add(d);else{off++;let count=(labels.get(d)||0)+1;labels.set(d,count);max=Math.max(max,count)}
    }
    for(const d of local)if(labels.has(d))overlaps++;
    const K=labels.size+local.size-overlaps;
    if(details){
     let collisions=[];
     if(labels.size<off||overlaps){
      const want=new Set([...labels].filter(([d,v])=>v>1||local.has(d)).map(([d])=>d));
      for(const p of a)for(const q of b){let d=N([p.z[0]-q.z[0],p.z[1]-q.z[1]])/Q;if(want.has(d))collisions.push({d:String(d),h:p.h,g:q.h,j:p.j,l:q.j})}
     }return {K,offEdges:off,offLabels:labels.size,localLabels:local.size,overlaps,maxOffMultiplicity:max,collisions};
    }return K
   }
   let ks=row.shifts.map(Number),base=score(ks,true),best=base.K,initial=ks.slice(),trials=0,improvements=0,exceptional=0;
   // Exhaustive single-axis replacements from the baseline. Also deterministic paired/random joint assignments.
   for(let h=0;h<m;h++)for(const k of shift[h]){
     if(k===ks[h])continue;let cand=ks.slice();cand[h]=k;let v=score(cand);trials++;if(v<base.K)exceptional++;
     if(v<best){ks=cand;best=v;improvements++}
   }
   let seed=123456789;const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
   for(let t=0;t<160;t++){let cand=shift.map(x=>x[rng()%x.length]);let v=score(cand);trials++;if(v<base.K)exceptional++;if(v<best){best=v;ks=cand;improvements++}}
   out.push({Q:row.Q,L,n:row.n,H,choices:shift.map(x=>x.length),initial,final:ks,baseline:base,optimized:score(ks,true),trials,improvements,exceptional});
 }return out
}
console.log(JSON.stringify(shiftedSearch(JSON.parse(fs.readFileSync(process.argv[2]||'unit-quotient.json','utf8'))),null,2));
