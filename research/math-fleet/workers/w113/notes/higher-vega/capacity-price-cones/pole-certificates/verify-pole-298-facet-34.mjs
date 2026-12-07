import fs from 'node:fs';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';
import {rankMod,poleOrderList} from './verify-pole-extreme-fibers.mjs';
import {physicalTable,adaptiveCatalog} from './verify-pole-296-pyramids.mjs';

function verifyScaled(V,rows,adj,orders,opts,physicalTable,rankMod,cert) {
  const check=(p,m)=>{if(!p)throw Error(m);};
  const h=V[0].map((_,i)=>V[0].map((_,j)=>+(i===j))).concat(rows)[cert.facet],all=V.map((w,i)=>w.reduce((s,x,j)=>s+x*h[j],0)===0?i:-1).filter(i=>i>=0).concat(cert.apex);
  check(all.length===2671&&V[cert.apex].reduce((s,x,i)=>s+x*h[i],0)>0,'original opposing facet');
  const om=new Set(cert.omit),ids=all.filter(i=>!om.has(i)),index=new Map(ids.map((n,i)=>[n,i]));
  check(om.size===37&&[...om].every(i=>all.includes(i))&&ids.length===2634&&rankMod(ids.map(i=>V[i]))===16,'retained rank');
  const mix=cert.mixture,M=mix.reduce((s,e)=>s+e[1],0),K=mix.length,N=ids.length,L=16*K,W=new Int32Array(N),Z=new Int32Array(N*L),AZ=new Int32Array(N*L);
  check(mix.every(([k,u])=>Number.isSafeInteger(k)&&k>=0&&Number.isSafeInteger(u)&&u>0),'mixture');
  for(let i=0;i<N;i++){
    const w=V[ids[i]],t=physicalTable(w,adj,orders,opts);W[i]=t.W;
    for(let k=0;k<K;k++){const [key,u]=mix[k],z=t.bytes.subarray(16*key,16*(key+1)),base=i*L+16*k;
      check(z.length===16&&z.every((v,j)=>v>=0&&v<=2*w[j])&&z.reduce((s,v)=>s+v,0)===t.W,'half');
      for(let j=0;j<16;j++){Z[base+j]=z[j];const q=u*z.reduce((a,v,h)=>a+v*((adj[j]>>h)&1),0);check(q<2**31,'price range');AZ[base+j]=q;}
    }
  }
  check(100*M*Math.max(...W)**2<Number.MAX_SAFE_INTEGER,'integer range');
  const scale=Array(N).fill(1n),seen=new Set;
  for(const [id,s]of cert.scale){check(index.has(id)&&Number.isSafeInteger(s)&&s>0&&!seen.has(id),'positive scaling');seen.add(id);scale[index.get(id)]=BigInt(s);}
  const diag=Array(N).fill(0n),cost=Array(N).fill(0n);let negative=0;
  for(let i=0;i<N;i++)for(let j=0;j<=i;j++){
    let c=0;const a=i*L,b=j*L;for(let x=0;x<L;x++)c+=Z[a+x]*AZ[b+x];
    const q=4*M*W[i]*W[j]-25*c;check(Number.isSafeInteger(q),'integer coefficient');
    if(i===j){check(q>=0,'diagonal');diag[i]=BigInt(q);}
    else if(q<0){negative++;const x=BigInt(-q);cost[i]+=x*scale[j];cost[j]+=x*scale[i];}
  }
  let min=null,incident=0;
  for(let i=0;i<N;i++){const r=diag[i]*scale[i]-cost[i];check(r>=0n,'scaled comparison matrix');if(cost[i]){incident++;if(min===null||r<min)min=r;}}
  return {representative:298,facet:cert.facet,apex:cert.apex,original_generators:all.length,retained_generators:N,omitted_generators:om.size,projective_dimension:15,unordered_positions:N*(N+1)/2,negative_offdiagonal_coefficients:negative,incident_generators:incident,minimum_scaled_residual_on_incident_generators:String(min)};
}
const read=file=>JSON.parse(fs.readFileSync(new URL(file,import.meta.url),'utf8'));
const input=read('pole-physical-skeleton-input.json').find(x=>x.u===63),rows=exactPhysical(63,input),V=vHull(rows,{cap:60000}).V,adj=physicalAdj(),orders=poleOrderList(adj);
console.log(JSON.stringify(verifyScaled(V,rows,adj,orders,adaptiveCatalog(adj,orders),physicalTable,rankMod,read('pole-298-facet-34-scaled.json')),null,2));
