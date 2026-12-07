"use strict";
const fs=require("node:fs");
function exactSparseProjection(input){
 const S=input.S,mode=input.mode,p=BigInt(input.prime),D=S.reduce((a,b)=>a*b,1),period=2*mode*D;
 const F=[0n,1n],mod=x=>(x%p+p)%p;for(let i=2;i<=6*D+1;i++)F.push((F[i-1]+F[i-2])%p);
 const returns=n=>F[n]===0n&&F[n+1]===1n;
 if(!returns(period)||[2,...mode===3?[3]:[],...S].some(q=>returns(period/q)))throw Error("period");
 const phases=Array.from({length:6},(_,j)=>Array.from({length:D},(_,t)=>F[6*t+j]**2n%p));
 const sides=new Map();
 for(let i=0;i<D;i++)for(let h=0;h<2;h++){const x=F[6*i+2*h+2],k=sides.get(x)||[0,0];k[h]++;sides.set(x,k)}
 const sorted=[...sides].sort((a,b)=>a[0]<b[0]?-1:1),M=sorted.length,comps=[];
 for(let mask=1;mask<=7;mask++)comps.push(S.reduce((n,q,i)=>mask&(1<<i)?n:n*q,1));
 const tables=[],reps=[],relations=[];let mergedNodes=0;
 function relation(a,b){const d=mod(a[1]-a[0]);
  for(const sign of [1,-1])for(let offset=0;offset<D;offset++){
   if(mod(b[(offset+sign+D)%D]-b[offset])!==d)continue;
   const shift=mod(b[offset]-a[0]);if(a.every((x,t)=>mod(b[(offset+sign*t+D)%D]-x)===shift))return {sign,offset,shift:String(shift)};
  }return null;}
 for(let phase=0;phase<6;phase++){
  const ys=phases[phase];let reuse=false;
  for(const k of reps){const h=relation(phases[k],ys);if(h){relations.push({rep:k,...h});tables.push(tables[k]);reuse=true;break}}
  if(reuse)continue;reps.push(phase);relations.push({rep:phase,sign:1,offset:0,shift:"0"});
  const by=new Map();ys.forEach((y,t)=>{let g=by.get(y);if(!g){g=[];by.set(y,g)}g.push(t)});
  const heap=[];
  function descend(i){for(;;){let child=i*2+1;if(child>=heap.length)return;if(child+1<heap.length&&heap[child+1].v<heap[child].v)child++;
    if(heap[i].v<=heap[child].v)return;[heap[i],heap[child]]=[heap[child],heap[i]];i=child}}
  for(const [y,ts] of by){let low=0,hi=M;while(low<hi){const mid=(low+hi)>>1;if(sorted[mid][0]+y<p)low=mid+1;else hi=mid}
    const idx=low%M;const groups=comps.map(c=>{const map=new Map();for(const t of ts){let k=t%c;map.set(k,(map.get(k)||0)+1)}return [...map]});
    heap.push({idx,left:M,v:(sorted[idx][0]+y)%p,y,groups});
  }
  for(let i=(heap.length>>1)-1;i>=0;i--)descend(i);
  const cols=comps.map(c=>[new Int32Array(c).fill(-1),new Int32Array(c),new Int32Array(c)]);
  let last=-1n,stamp=0,mass0=0,mass1=0;const maxima=comps.map((_,i)=>[i+1,0,0,0]);
  while(heap.length){const node=heap[0],v=node.v,idx=node.idx,[a,b]=sorted[idx][1];if(v!==last){if(v<last)throw Error("unordered merge");last=v;stamp++}
    mergedNodes++;
    for(let j=0;j<7;j++){const [time,A,B]=cols[j],max=maxima[j];
      for(const [t,m] of node.groups[j]){if(time[t]!==stamp){time[t]=stamp;A[t]=0;B[t]=0}
        A[t]+=a*m;B[t]+=b*m;if(A[t]>max[1])max[1]=A[t];if(B[t]>max[2])max[2]=B[t];if(A[t]+B[t]>max[3])max[3]=A[t]+B[t];
        if(j===6){mass0+=a*m;mass1+=b*m}
      }
    }
    if(--node.left){node.idx=(idx+1)%M;let n=sorted[node.idx][0]+node.y;node.v=n>=p?n-p:n}
    else{const end=heap.pop();if(heap.length)heap[0]=end}
    if(heap.length)descend(0);
  }
  if(mass0!==D*D||mass1!==D*D)throw Error("pair mass");tables.push(maxima);
 }
 return {support:S,mode,prime:input.prime,period,phases:tables,representatives:reps,relations,merged_nodes:mergedNodes};
}
function auditSparseProjection(row,allPhases=false){
 const p=BigInt(row.prime),S=row.support,D=S.reduce((a,b)=>a*b,1),fib=[0n,1n],mod=x=>(x%p+p)%p;
 for(let i=2;i<=12;i++)fib.push(fib[i-1]+fib[i-2]);
 function phase(j){const f=[fib[j],fib[j+6]];for(let t=2;t<D;t++)f.push(mod(18n*f[t-1]-f[t-2]));return f}
 const xs=[phase(2),phase(4)],square=Array.from({length:6},(_,j)=>phase(j).map(x=>x*x%p));
 let pairs=0;
 for(let j=0;j<6;j++){
  const rel=row.relations[j],u=rel.rep;
  const shift=BigInt(rel.shift);
  for(let i=0;i<D;i++)if(mod(square[u][i]+shift)!==square[j][(rel.sign*i+rel.offset+D)%D])throw Error("unverified phase permutation");
  if(!allPhases&&u!==j){if(JSON.stringify(row.phases[j])!==JSON.stringify(row.phases[u]))throw Error("translated fibre mismatch");continue}
  for(let mask=1;mask<8;mask++){
   const comp=S.reduce((z,q,i)=>mask&(1<<i)?z:z*q,1),out=[mask,0,0,0],radix=D*D+1;
   if((2*radix)**2>=Number.MAX_SAFE_INTEGER)throw Error("pair packing exceeds exact range");
   for(let g=0;g<comp;g++){
    const counts=new Map();
    for(let t=g;t<D;t+=comp){const y=square[j][t];for(let h=0;h<2;h++)for(const x of xs[h]){
      const key=(x+y)%p;counts.set(key,(counts.get(key)||0)+(h?radix:1));pairs++;
    }}
    for(const v of counts.values()){const a=v%radix,b=Math.floor(v/radix);out[1]=Math.max(out[1],a);out[2]=Math.max(out[2],b);out[3]=Math.max(out[3],a+b)}
   }
   if(JSON.stringify(out)!==JSON.stringify(row.phases[j][mask-1]))throw Error("exact fibre mismatch in phase "+j+" mask "+mask);
  }
 }
 return {prime:row.prime,pair_visits:pairs,phases:6,masks:7};
}
module.exports={exactSparseProjection,auditSparseProjection};
if(require.main===module){for(const name of process.argv.slice(2))for(const z of JSON.parse(fs.readFileSync(name,"utf8"))){const f=exactSparseProjection({S:z.support,mode:z.mode,prime:z.prime});if(JSON.stringify(f)!==JSON.stringify(z))throw Error("heap replay mismatch");console.log(JSON.stringify(auditSparseProjection(z)));}}
