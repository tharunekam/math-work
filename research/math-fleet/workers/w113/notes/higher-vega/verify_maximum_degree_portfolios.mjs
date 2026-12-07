import { readFileSync } from 'node:fs';
const packet=JSON.parse(readFileSync(new URL('maximum-degree-policies.json',import.meta.url)));
function admissible(packet,domain){
 const {adjacencyMasks:adj,regularVector:R,scaledInverse:B}=packet;
 const labels=adj.map((_,i)=>i),{num,den}=domain;const ck=(v,s)=>{if(!v)throw Error(s);};
 const sum=a=>a.reduce((x,y)=>x+y,0);
 if(domain.kind==='max-degree'){
  ck(62*num>21*den&&sum(R)===62,'nonempty degree region');
  for(const i of labels){
   ck(sum(labels.map(j=>(adj[i]>>j&1)*R[j]))===21,'regular vector');
   for(const k of labels)ck(sum(labels.map(j=>(adj[i]>>j&1)*B[j][k]))===21*Number(i===k),'integer inverse');
  }
  const rows=adj.map(m=>labels.map(i=>num-den*(m>>i&1))).concat(labels.map(i=>labels.map(j=>Number(i===j))));
  const initial=labels.map(j=>labels.map(i=>num*R[i]*R[j]-(62*num-21*den)*B[i][j]));
  initial.forEach((x,j)=>{ck(sum(x)===21*den*R[j],'degree simplex denominator');
   for(const i of labels)ck(sum(rows[i].map((v,k)=>v*x[k]))===(i===j?21*den*(62*num-21*den):0),'degree simplex slack');
  });
  return closePoly(labels,[],rows,initial);
 }
 ck(domain.kind==='independence','domain kind');
 const {mask}=domain,sites=labels.filter(i=>mask>>i&1),sets=[];
 const independent=s=>sites.every(i=>!(s>>i&1)||!(adj[i]&s));
 for(let s=mask;s;s=(s-1)&mask)if(independent(s)&&sites.every(i=>(s>>i&1)||(s&adj[i])))sets.push(s);
 sets.sort((a,b)=>a-b);
 const eye=sites.map(i=>sites.map(j=>Number(i===j)));
 const rows=eye.concat(sets.map(s=>sites.map(i=>num-den*(s>>i&1))));
 return closePoly(sites,sets,rows,eye);
}
function closePoly(sites,sets,rows,initial){
  const n=sites.length;
  const gcd=(a,b)=>b===0?Math.abs(a):gcd(b,a%b);
  const normalize=x=>{if(x.some(v=>!Number.isSafeInteger(v)))throw Error("vertex arithmetic");let g=x.reduce(gcd,0);return x.map(v=>v/g);};
  const dot=(r,x)=>r.reduce((s,b,i)=>s+b*x[i],0);
  const pop=x=>{let n=0;while(x){x&=x-1n;n++;}return n;};
  const rankCache=new Map();
  const bgcd=(a,b)=>b===0n?(a<0n?-a:a):bgcd(b,a%b);
  function rank(m){
    if(rankCache.has(m))return rankCache.get(m);
    const r=rows.filter((_,i)=>(m>>BigInt(i))&1n).map(v=>v.map(BigInt));let h=0;
    for(let j=0;j<n&&h<r.length;j++){
      let k=h;while(k<r.length&&r[k][j]===0n)k++;if(k===r.length)continue;
      [r[h],r[k]]=[r[k],r[h]];const row=r[h],c=row[j];
      for(let i=h+1;i<r.length;i++){const q=r[i][j];if(q===0n)continue;
        for(let l=j;l<n;l++)r[i][l]=c*r[i][l]-q*row[l];
        const g=r[i].reduce(bgcd,0n);if(g>1n)for(let l=j;l<n;l++)r[i][l]/=g;
      }h++;
    }
    rankCache.set(m,h);return h;
  }
  let v=initial.map((x,i)=>({x:normalize(x),a:(1n<<BigInt(n))-1n-(1n<<BigInt(i))}));
  const rounds=[];
  for(let j=n;j<rows.length;j++){
    
    const pos=[],neg=[],out=new Map();
    for(const z of v){
      const d=dot(rows[j],z.x);if(d<0){neg.push([z,-d]);continue;}
      if(d===0)z.a|=1n<<BigInt(j);else pos.push([z,d]);
      out.set(z.x.join(','),z);
    }
    for(const [a,da] of pos)for(const [b,db] of neg){
      const common=a.a&b.a;if(pop(common)<n-2||rank(common)!==n-2)continue;
      const x=normalize(a.x.map((q,i)=>q*db+b.x[i]*da)),key=x.join(',');
      if(!out.has(key))out.set(key,{x,a:common|(1n<<BigInt(j))});
    }
    v=[...out.values()];rounds.push(v.length);
  }
  return {sites,sets,vertices:v.map(z=>z.x),rounds};
}
function verifyPolicy(poly,adj,packet){
 const ck=(x,s)=>{if(!x)throw Error(s);};
 const {sites,vertices}=poly,n=sites.length,N=vertices.length,S=vertices.map(r=>r.reduce((a,b)=>a+b,0));
 const A=sites.map(i=>sites.map((k,j)=>adj[i]>>k&1?j:-1).filter(v=>v>=0));
 const sum=new Float64Array(N*(N+1)/2);let tot=0;
 for(const {order,greedy,numer} of packet.policies){
   ck(numer>0&&Number.isSafeInteger(numer)&&[0,1,2].includes(greedy),'policy metadata');
   ck(order.length===n&&new Set(order).size===n&&order.every(i=>i>=0&&i<n),'permutation');
   tot+=numer;
   const xs=vertices.map((v,h)=>{
     const x=Array(n).fill(0),left=[...order];let need=S[h];
     while(need>0){
       let j=0;
       if(greedy){
        let best=Infinity;
        for(let k=0;k<left.length;k++){
         const score=40*n*A[left[k]].reduce((s,i)=>s+x[i],0)+(greedy===2?2*S[h]*k:0);
         if(score<best){best=score;j=k;}
        }
       }
       const i=left.splice(j,1)[0],take=Math.min(need,2*v[i]);x[i]=take;need-=take;
     }
     ck(x.every((q,i)=>0<=q&&q<=2*v[i])&&x.reduce((a,b)=>a+b,0)===S[h],'physical capacity');
     return x;
   });
   const ds=xs.map(x=>A.map(ng=>ng.reduce((s,i)=>s+x[i],0)));
   let r=0;
   for(let i=0;i<N;i++)for(let j=0;j<=i;j++){
     let products=0;for(let k=0;k<n;k++)products+=xs[i][k]*ds[j][k];
     sum[r++]+=numer*products;
   }
 }
 ck(tot===packet.denominator,'distribution');
 let num=0n,den=1n,idx=[],r=0;
 for(let i=0;i<N;i++)for(let j=0;j<=i;j++){
   const v=sum[r++];ck(Number.isSafeInteger(v),'exact numerator');
   const a=BigInt(v),b=8n*BigInt(S[i])*BigInt(S[j])*BigInt(tot);
   if(a*den>num*b){num=a;den=b;idx=[i,j];}
 }
 const gcd=(a,b)=>b===0n?a:gcd(b,a%b),g=gcd(num,den);
 return {rays:N,polarizations:r,policies:packet.policies.length,maxNumerator:String(num/g),
   maxDenominator:String(den/g),extremalPair:idx,strict:num*50n<den};
}

const results=[];
for(const d of packet.domains){
 const p=admissible(packet,d);
 const inf=d.kind==='independence'?p.sets.length:16;
 const res=verifyPolicy(p,packet.adjacencyMasks,d);
 if(!res.strict)throw Error('unresolved polarization');
 results.push({kind:d.kind,num:d.num,den:d.den,mask:d.mask??null,initialRowTests:inf,vertexCounts:p.rounds,...res});
}
for(const {mask,rep,map} of packet.minimalIsomorphisms){
 const a=packet.adjacencyMasks;
 if(map.reduce((s,[i])=>s|(1<<i),0)!==mask||map.reduce((s,[_,j])=>s|(1<<j),0)!==rep||
    map.length!==12||!map.every(([i,j])=>map.every(([k,l])=>(a[i]>>k&1)===(a[j]>>l&1))))throw Error('original isomorphism');
}
console.log(JSON.stringify(results,null,2));
