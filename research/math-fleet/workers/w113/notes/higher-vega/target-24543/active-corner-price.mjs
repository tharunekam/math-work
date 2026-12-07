// Exact feasible endpoint enumeration. Floating-point dual weights choose candidates;
// an independent integer certificate is required before any chart is accepted.
export function makeCornerOracle({rounds=7,starts=3,sweeps=5,balancedOnly=false,restartSharp=false}={}) {
 let calls=0;
 const geometry=new Map();
 function endpoints(v,nb) {
  const key=nb.join(',')+'|'+v.join(',');
  if(geometry.has(key))return geometry.get(key);
  const n=v.length, count=1<<n, mass=new Float64Array(count), energy=new Float64Array(count);
  let support=0;
  for(let j=0;j<n;j++)if(v[j])support|=1<<j;
  for(let m=1;m<count;m++){
   const prev=m&(m-1), j=31-Math.clz32(m^prev);
   mass[m]=mass[prev]+v[j];energy[m]=energy[prev]+v[j]*mass[prev&nb[j]];
  }
  const S=mass[support], records=[];
  for(let m=support;;m=(m-1)&support){
   const r=S-2*mass[m];
   if(r===0) records.push([m,n,0,8*energy[m]]);
   if(r>0) for(let pk=support^m;pk;pk&=pk-1){
    const j=31-Math.clz32(pk&-pk);
    if(r<2*v[j])records.push([m,j,r,8*energy[m]+4*r*mass[m&nb[j]]]);
   }
   if(m===0)break;
  }
  let equality=false;
  if(balancedOnly){
   const nz=v.flatMap((x,i)=>x?[i]:[]);
   equality=nz.length===5 && nz.every(i=>v[i]===v[nz[0]]&&nz.filter(j=>(nb[i]>>j)&1).length===2);
  }
  const out={records:equality?records.filter(([m,j,r,e])=>25*e===4*S*S):records,support,equality};
  if(!out.records.length)throw Error('corner has no permitted physical endpoint');
  geometry.set(key,out);
  return out;
 }
 return function price({V,S,nb,pol,ranking,dual,dualValue,sharpPolicies}){
  if(calls++>=rounds)return [];
  const n=nb.length, active=new Map(), answers=[];
  const row=i=>{if(!active.has(i))active.set(i,{sq:0,adj:[]});return active.get(i);};
  for(const {i,j,weight} of dual){
   if(i===j)row(i).sq+=weight/S[i];
   else {row(i).adj.push([j,weight/S[j]]);row(j).adj.push([i,weight/S[i]]);}
  }
  if(!active.size)return [];
  let startNumber=0;
  for(const [k] of ranking.slice(0,starts)){
   const ordinal=startNumber++;
   const Y=new Uint16Array(pol[k].Y),D=new Uint16Array(pol[k].D);
   if(balancedOnly)for(let i=0;i<V.length;i++){
    const v=V[i],nz=v.flatMap((x,t)=>x?[t]:[]);
    if(nz.length!==5||!nz.every(j=>v[j]===v[nz[0]]&&nz.filter(t=>(nb[j]>>t)&1).length===2))continue;
    const off=i*n;let current=0;for(let t=0;t<n;t++)current+=Y[off+t]*D[off+t];
    if(25*current===4*S[i]*S[i]&&(!restartSharp||ordinal%3===0))continue;
    const sum=nz.reduce((m,t)=>m+(1<<t),0),rules=sharpPolicies?.[sum];
    const stored=rules?.[(calls+ordinal)%rules.length];
    const [m,j,r]=endpoints(v,nb).records[(calls+k)%endpoints(v,nb).records.length];
    for(let t=0;t<n;t++)Y[off+t]=stored?v[nz[0]]*stored[t]:2*v[t]*((m>>t)&1)+(j===t?r:0);
    for(let t=0;t<n;t++){let a=0;for(let g=0;g<n;g++)a+=((nb[t]>>g)&1)*Y[off+g];D[off+t]=a;}
   }
   for(let sweep=0;sweep<sweeps;sweep++){
    let changed=0;
    const order=[...active];if(sweep%2)order.reverse();
    for(const [i,{sq,adj}] of order){
     const field=new Float64Array(n);
     for(const [j,weight] of adj)for(let t=0;t<n;t++)field[t]+=weight*D[j*n+t];
     const v=V[i],z=i*n,{records}=endpoints(v,nb),cost=new Float64Array(1<<n);
     for(let m=1;m<cost.length;m++){
      const b=m&-m,j=31-Math.clz32(b);cost[m]=cost[m^b]+2*v[j]*field[j];
     }
     let best=0;
     for(let t=0;t<n;t++)best+=Y[z+t]*(field[t]+sq*D[z+t]);
     let winner=null;
     for(const e of records){
      const [m,j,r,q]=e, value=cost[m]+(r?r*field[j]:0)+sq*q;
      if(value<best-1e-10){best=value;winner=e;}
     }
     if(!winner)continue;
     const [m,j,r]=winner;
     for(let t=0;t<n;t++){
      const y=2*v[t]*((m>>t)&1)+(t===j?r:0);Y[z+t]=y;
      if(Y[z+t]!==y)throw Error('physical coordinate overflow');
     }
     for(let t=0;t<n;t++){
      let a=0;for(let g=0;g<n;g++)a+=((nb[t]>>g)&1)*Y[z+g];D[z+t]=a;
      if(D[z+t]!==a)throw Error('physical neighbor sum overflow');
     }
     changed++;
    }
    if(!changed)break;
   }
   let val=0;
   for(const {i,j,weight} of dual){let x=0;for(let t=0;t<n;t++)x+=Y[i*n+t]*D[j*n+t];val+=weight*25*x/(4*S[i]*S[j]);}
   if(val<dualValue-1e-7)answers.push({physical:true,Y,D});
  }
  return answers;
 };
}
