function experiment(){
 const abs=x=>x<0n?-x:x, gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a}, N=z=>z[0]*z[0]+z[1]*z[1], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], bar=a=>[a[0],-a[1]], add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], dot=(a,b)=>a[0]*b[0]+a[1]*b[1], div=(a,b)=>{let z=mul(a,bar(b)),d=N(b);if(z[0]%d||z[1]%d)throw Error("nonintegral");return[z[0]/d,z[1]/d]}, eq=(a,b)=>a[0]===b[0]&&a[1]===b[1];
 const assert=(x,m)=>{if(!x)throw Error(m)};
 function gp(p){for(let x=1;x*x<p;x++){let y=Math.floor(Math.sqrt(p-x*x));if(x*x+y*y===p)return[BigInt(x),BigInt(y)]}throw Error("not split")}
 const cases=[[8,2,5,[13,17,29,37]],[16,2,5,[13,17,29,37]],[24,2,5,[13,17,29,37]],[32,2,5,[13,17,29,37]],[24,2,5,[13,17,101,109]],[12,3,5,[13,17,29,37,41,53,61,73,89]],[24,3,5,[13,17,29,37,41,53,61,73,89]],[24,2,13,[5,17,29,37]]];
 let out=[],edges=0,replay=0,witnesses=0,allDirectionChecks=0;
 for(const [M,k,p0,ps] of cases){
  const s=M/k,g=k*k,n=M*M, a0=gp(p0), alphas=ps.map(gp), G=alphas.reduce(mul,a0), Q=N(G), scale=bar(G), q=alphas.map(z=>BigInt(p0)*N(z)), t=alphas.map(z=>{let z0=mul(a0,z);return mul(z0,z0)}), w=alphas.map((z,j)=>mul(div(scale,bar(mul(a0,z))),mul(a0,z)));
  let A=[];for(let x=0;x<M;x++)for(let y=0;y<M;y++)A.push([BigInt(x),BigInt(y)]);
  const Aint=A.map(a=>mul(scale,a));
  const rows=[];
  for(const mode of ["tile","interleave"]){
   let C=Array.from({length:g},()=>[]);
   for(const a of A){let x=Number(a[0]),y=Number(a[1]);let j=mode==="tile"?Math.floor(x/s)*k+Math.floor(y/s):(x%k)*k+y%k;C[j].push(a)}
   const B=C.flatMap((c,j)=>c.map(z=>({j,c:z,b:add(mul(scale,z),w[j])})));
   assert(B.length===n,"balance");assert(new Set([...Aint,...B.map(z=>z.b)].map(z=>z.join(","))).size===2*n,"distinct");
   let rad=[...Aint,...B.map(z=>z.b)].reduce((a,z)=>N(z)>a?N(z):a,0n);
   let P=new Set(), classP=Array.from({length:g},()=>new Set()), pins=[],both=0,crossPinLabels=0, crossPinCommon=0, spectrumGcd=0n;
   for(let i=0;i<n;i++){
     let pm=new Map(), Pj=Array.from({length:g},()=>new Set());
     for(const b of B){
       let j=b.j,u=sub(A[i],b.c);
       let L=(Q/q[j])*(q[j]*(N(u)+1n)-2n*dot(t[j],u));
       // Independent scaled Cartesian norm replay.
       let L2=N(sub(Aint[i],b.b));assert(L===L2&&L>0n,"formula mismatch");edges++;replay++;
       let key=L.toString();P.add(key);classP[j].add(key);Pj[j].add(key);spectrumGcd=gcd(spectrumGcd,L);
       pm.set(key,(pm.get(key)||0)|(1<<j));
     }
     let cp=0,cc=0;for(const [L,mask] of pm)if((mask&(mask-1))!==0){cp++;if(Q/gcd(Q,BigInt(L))===BigInt(p0))cc++}
     if(cp)both++;crossPinLabels+=cp;crossPinCommon+=cc;pins.push(pm.size);
   }
   const share=new Map();for(let j=0;j<g;j++)for(const L of classP[j])share.set(L,(share.get(L)||0)+1);
   const shared=[...share].filter(([L,c])=>c>1), sharedCommon=shared.filter(([L,c])=>Q/gcd(Q,BigInt(L))===BigInt(p0));
   const pair=[];
   for(let j=0;j<g;j++)for(let l=j+1;l<g;l++){
     let ct=0,common=0;for(const L of classP[j])if(classP[l].has(L)){ct++;if(Q/gcd(Q,BigInt(L))===BigInt(p0))common++}
     // Construct genuine shared labels by v=bar(alpha_j alpha_l)*h, using actual displacement sets.
     const Uj=new Set(),Ul=new Set();for(const a of A)for(const c of C[j])Uj.add(sub(a,c).join(","));for(const a of A)for(const c of C[l])Ul.add(sub(a,c).join(","));
     let cert=new Set();
     const den=bar(mul(alphas[j],alphas[l]));
     for(let x=-M;x<=M;x++)for(let y=-M;y<=M;y++){
       let v=mul(den,[BigInt(x),BigInt(y)]),u1=mul(alphas[j],div(v,bar(alphas[j]))),u2=mul(alphas[l],div(v,bar(alphas[l])));
       if(!Uj.has(u1.join(","))||!Ul.has(u2.join(",")))continue;
       let l0=(Q/BigInt(p0))*(BigInt(p0)*(N(v)+1n)-2n*dot(mul(a0,a0),v));
       assert(classP[j].has(l0.toString())&&classP[l].has(l0.toString()),"transport witness");
       cert.add(l0.toString());witnesses++;
     }
     pair.push({j,l,shared:ct,common,certified:cert.size});
   }
   // Verify the primitive-direction congruence for all actual equal-distance
   // pin pairs at one target per class. Grouping by label avoids all-pairs cost.
   for(let j=0;j<g;j++){
     let c=C[j][0],b=add(mul(scale,c),w[j]), groups=new Map();
     for(let i=0;i<n;i++){let L=N(sub(Aint[i],b)).toString();if(!groups.has(L))groups.set(L,[]);groups.get(L).push(A[i])}
     for(const group of groups.values())for(let i=0;i<group.length;i++)for(let h=i+1;h<group.length;h++){
       let d=sub(group[h],group[i]),v=d.map(x=>x/gcd(d[0],d[1]));assert(dot(t[j],v)%q[j]===0n,"primitive direction");assert(N(v)%q[j]===0n,"isotropic direction");allDirectionChecks++;
     }
   }
   rows.push({mode,K:P.size,classTotal:classP.reduce((a,b)=>a+b.size,0),shared:shared.length,sharedCommon:sharedCommon.length,maxClasses:Math.max(...share.values()),minPin:Math.min(...pins),maxPin:Math.max(...pins),pinsWithCrossClass:both,crossPinLabels,crossPinCommon,spectrumGcd:spectrumGcd.toString(),subperiod:rad<Q*Q,radiusSquared:rad.toString(),pair});
  }
  out.push({M,k,p0,ps,n,Q:Q.toString(),rows})
 }
 return {cases:out,completeMixedEdges:edges,cartesianReplayEdges:replay,transportWitnesses:witnesses,primitiveDirectionCertificates:allDirectionChecks}
}
console.log(JSON.stringify(experiment(),null,2));
