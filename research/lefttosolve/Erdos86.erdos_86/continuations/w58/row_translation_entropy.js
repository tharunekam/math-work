"use strict";

// Exact integer replay on the even shore of Q3.
function check(ok,label){if(!ok)throw Error(label);}
function pop(x){let t=0;for(;x;x&=x-1)t++;return t;}
const N=4,even=[0,3,5,6],index=new Map(even.map((x,i)=>[x,i]));
const sign=(s,x)=>pop(s&x)%2?-1:1;

function transform(a) {
  return [0,1,2,3].map(s=>a.reduce((v,b,x)=>v+b*sign(s,x),0));
}
const raws=[];
for(let mask=1;mask<16;mask++)raws.push([0,1,2,3].map(x=>(mask>>x)&1));
raws.push([1,3,0,4],[3,2,1,1],[1,1,1,5]);
const laws=raws.map(weights=>{
  const size=weights.reduce((a,b)=>a+b,0),W=transform(weights),basis=[0];
  for(let t=1;t<N;t++)if(2*Math.abs(W[t])>size&&!basis.includes(t)) {
    const additional=basis.map(s=>s^t);
    basis.push(...additional);
  }
  return {weights,size,W,mask:basis.reduce((m,t)=>m|(1<<t),0)};
});
const kernels=new Map();
for(const i of laws) for(const j of laws) {
  const C=i.mask&j.mask;
  if(kernels.has(C))continue;
  kernels.set(C,[0,1,2,3].filter(x=>[0,1,2,3].every(t=>!(C&(1<<t))||sign(t,x)===1)));
}
function row(mask,i) {
  return even.map(x=>(mask>>(4*i+(x&((1<<i)-1))+((x>>>(i+1))<<i)))&1);
}
function smoothed(f,law) {
  return [0,1,2,3].map(x=>law.weights.reduce((s,w,z)=>s+w*f[x^z],0));
}
const profiles=new Set(), minDefect=new Map();
let immune=0,profileCount=0;
let products=0,commonProducts=0,lower=0,entered=0,fullLaws=0;
let rectangleDifference=0,exactSupportChoices=0,nonuniformLawTests=0;
for(let graph=0;graph<4096;graph++) {
  const F=[0,1,2].map(i=>row(graph,i));
  const allImmune=F.every((row,i)=>F.every((other,j)=>{
    if(i===j)return true;
    const d=index.get((1<<i)^(1<<j));
    return row.every((b,x)=>!b||!row[x^d]) || other.every((b,x)=>!b||!other[x^d]);
  }));
  if(allImmune){immune++;profiles.add(F.map(f=>f.reduce((s,x)=>s+x,0)).join(","));}
  const counts=F.map(f=>f.reduce((s,b)=>s+b,0));
  let fullUniform=0;
  for(let i=0;i<3;i++)for(let j=i+1;j<3;j++) {
    const d=index.get((1<<i)^(1<<j));
    const mass=f=>f.reduce((s,b,x)=>s+b*f[x^d],0);
    fullUniform+=mass(F[i])*mass(F[j]);
  }
  const key=counts.join(",");
  minDefect.set(key,Math.min(minDefect.get(key)??Infinity,fullUniform));
  const A=F.map(f=>laws.map(l=>smoothed(f,l)));
  for(let i=0;i<3;i++) for(let j=i+1;j<3;j++) {
    const d=index.get((1<<i)^(1<<j));
    const g=F[i].map((w,x)=>w*F[i][x^d]),h=F[j].map((w,x)=>w*F[j][x^d]);
    const u=transform(g),v=transform(h);
    const G=laws.map(l=>smoothed(g,l)),H=laws.map(l=>smoothed(h,l));
    for(let si=0;si<laws.length;si++)for(let sj=0;sj<laws.length;sj++) {
      const li=laws[si],lj=laws[sj],C=li.mask&lj.mask,K=kernels.get(C);
      let core=0,tail=0,total=0;
      for(let z=0;z<N;z++) {
        const t=li.W[z]*lj.W[z]*u[z]*v[z];
        if(C&(1<<z))core+=t;else tail+=t;
        total+=N*G[si][z]*H[sj][z];
      }
      const den=N**2*li.size*lj.size;
      check(core+tail===total,"convolution/Parseval product readback");
      check(8*Math.abs(tail)<=den,"different measures threshold one half");
      products++;if(si>=15||sj>=15)nonuniformLawTests++;
      if(si===sj){check(16*Math.abs(tail)<=den,"common measure squared threshold");commonProducts++;}
      if(K.includes(d)) {
        for(let x=0;x<N;x++) {
          let ai=0,aj=0,hi=0,hj=0;
          for(const z of K) {
            ai+=G[si][x^z];aj+=H[sj][x^z];hi+=A[i][si][x^z];hj+=A[j][sj][x^z];
          }
          check(ai>=Math.max(0,2*hi-li.size*K.length),"first projected Frechet bound");
          check(aj>=Math.max(0,2*hj-lj.size*K.length),"second projected Frechet bound");
          lower+=2;
        }
        entered++;
      }
    }
  }
  // Independently build all translated graphs from several distributions.
  if(graph%29===0 || graph===4095) {
    for(const ids of [[14,14,14],[15,16,17],[0,3,8],[4,10,6]]) {
      const ls=ids.map(i=>laws[i]),tot=ls.reduce((prod,l)=>prod*l.size,1);
      let direct=0,formula=0,squareFreeChoices=0,supportChoices=0;
      for(let x=0;x<4;x++)for(let y=0;y<4;y++)for(let z=0;z<4;z++) {
        const w=ls[0].weights[x]*ls[1].weights[y]*ls[2].weights[z];
        if(!w)continue;
        const offsets=[x,y,z];let hits=0;
        const shifted=F.map((f,i)=>f.map((_,a)=>f[a^offsets[i]]));
        for(let i=0;i<3;i++)for(let j=i+1;j<3;j++) {
          const d=index.get((1<<i)^(1<<j));
          for(let a=0;a<N;a++)hits+=shifted[i][a]*shifted[i][a^d]*shifted[j][a]*shifted[j][a^d];
        }
        direct+=w*hits;supportChoices++;
        if(!hits)squareFreeChoices++;
      }
      for(let i=0;i<3;i++)for(let j=i+1;j<3;j++) {
        const d=index.get((1<<i)^(1<<j));
        const gi=smoothed(F[i].map((w,x)=>w*F[i][x^d]),ls[i]);
        const gj=smoothed(F[j].map((w,x)=>w*F[j][x^d]),ls[j]);
        formula+=gi.reduce((s,v,x)=>s+v*gj[x],0)*(tot/(ls[i].size*ls[j].size));
      }
      check(formula===direct,"expected full squares in actual translated graphs");
      check((formula===0)===(squareFreeChoices===supportChoices),"square-free support equivalence");
      if(formula>0)rectangleDifference++;
      fullLaws++;exactSupportChoices+=supportChoices;
    }
  }
}
for(let i=0;i<=4;i++)for(let j=0;j<=4;j++)for(let k=0;k<=4;k++) {
  const legal=[i,j,k].filter(x=>x>2).length<=1;
  check(profiles.has([i,j,k].join(","))===legal,"all full-translation count vectors");
  const b=[i,j,k].map(m=>Math.max(0,2*m-4));
  check(minDefect.get([i,j,k].join(","))===b[0]*b[1]+b[0]*b[2]+b[1]*b[2],
    "sharp all-count full-translation defect");
  if(legal)profileCount++;
}

// Compare every rowwise parity sketch with its optimal predictor.
const subspaces=[[0],[0,1],[0,2],[0,3],[0,1,2,3]];
const sketch=[];
let spectralTailTests=0,approxPairTests=0,approxGraphs=0;
for(let mask=0;mask<16;mask++) {
  const f=Array.from({length:N},(_,x)=>(mask>>x)&1);
  const spectrum=transform(f.map(b=>2*b-1));
  sketch[mask]=subspaces.map(K=>{
    const h=f.map((_,x)=>K.reduce((s,k)=>s+f[x^k],0));
    const majorityMiss=h.reduce((s,a)=>s+Math.min(a,K.length-a),0);
    const W=[0,1,2,3].filter(s=>K.every(k=>sign(s,k)===1));
    const tail=spectrum.reduce((s,w,t)=>s+(W.includes(t)?0:w*w),0);
    check(tail*K.length>=2*N*majorityMiss,"twice sketch error <= signed Walsh tail");
    spectralTailTests++;
    return {K,majorityMiss};
  });
}
for(let mask=0;mask<4096;mask++){
  const f=[0,1,2].map(i=>row(mask,i));
  const ff=f.map(a=>a.reduce((s,b,x)=>s+(b<<x),0));
  const pairs=[[0,1],[0,2],[1,2]].map(([i,j])=>{
    const d=index.get((1<<i)^(1<<j));
    return {i,j,g:f[i].map((w,x)=>w*f[i][x^d]),h:f[j].map((w,x)=>w*f[j][x^d])};
  });
  if(pairs.some(({g,h})=>g.some((b,x)=>b&&h[x]))) continue;
  approxGraphs++;
  for(const {i,j,g,h} of pairs)for(const a of sketch[ff[i]])for(const b of sketch[ff[j]]){
    let e=0;
    for(const u of a.K)for(const v of b.K)for(let x=0;x<N;x++)e+=g[x^u]*h[x^v];
    check(e<=4*(a.majorityMiss*b.K.length+b.majorityMiss*a.K.length),"individual-pair sketch edit bound");
    approxPairTests++;
  }
}

// Every Boolean row on F2^3, every nonempty set of translation choices.
// W is generated by the characters of strictly positive bias > 1/2.
const bitN=8, tables=1<<bitN, all=Array.from({length:bitN},(_,i)=>i);
let translationEnergyTests=0,meanPredictionTests=0,forwardBallTests=0,basisEntropyTests=0;
const shiftSets=[];
for(let S=1;S<tables;S++){
  const Z=all.filter(x=>(S>>x)&1),m=Z.length;
  const bias=all.map(t=>Z.reduce((v,z)=>v+sign(t,z),0));
  const W=[0];let dim=0;
  for(let t=1;t<bitN;t++)if(2*bias[t]>m&&!W.includes(t)){
    const more=W.map(v=>v^t);W.push(...more);dim++;
  }
  check(3**(3*dim)*m**4<=2**(4*dim)*bitN**4,"base-two marginal entropy bound at bias one half");
  basisEntropyTests++;
  const kernel=all.filter(z=>W.every(t=>sign(t,z)===1));
  shiftSets.push({Z,m,bias,W,kernel});
}
for(let mask=0;mask<tables;mask++){
  const f=all.map(x=>(mask>>x)&1);
  const A=all.map(s=>all.reduce((a,x)=>a+(2*f[x]-1)*sign(s,x),0));
  const delta=all.map(z=>all.reduce((a,x)=>a+(f[x]!==f[x^z]),0));
  for(const {Z,m,bias,W,kernel:K} of shiftSets){
    const S=Z.reduce((s,z)=>s+delta[z],0),k=K.length;
    const rhs=A.reduce((s,a,t)=>s+a*a*(m-bias[t]),0);
    check(rhs===2*bitN*S,"exact displacement/Walsh identity");translationEnergyTests++;
    const misses=all.reduce((s,x)=>{
      const count=K.reduce((a,z)=>a+f[x^z],0);return s+Math.min(count,k-count);
    },0);
    check(misses*m<=2*S*k,"optimal predictor from high-bias span <= twice mean row displacement");
    meanPredictionTests++;
    check(K.every(z=>delta[z]*k<=2*misses),"entire predicting kernel is in twice-error translation ball");
    forwardBallTests++;
  }
}

let vcRows=0,maximalTranslateCovers=0,traceSauerChecks=0;
const comb=(n,k)=>{let v=1;for(let j=1;j<=k;j++)v=v*(n-j+1)/j;return k>n?0:v;};
for(let f=0;f<256;f++){
  const orbit=[...new Set(all.map(z=>all.reduce((m,x)=>m+(((f>>(x^z))&1)<<x),0)))];
  const m=orbit.length, tr=[];
  for(let S=0;S<256;S++)tr[S]=new Set(orbit.map(a=>a&S)).size;
  const vc=Math.max(...tr.map((count,S)=>count===2**pop(S)?pop(S):0));
  for(let S=0;S<256;S++){
    let bound=0;
    for(let j=0;j<=Math.min(vc,pop(S));j++)bound+=comb(pop(S),j);
    check(tr[S]<=bound,"shatter-dimension bound on every trace");
    traceSauerChecks++;
  }
  for(let h=0;h<=8;h++){
    const ball=orbit.filter(g=>pop(f^g)<=h).length;
    const conflict=orbit.map(a=>orbit.reduce((bits,g,j)=>bits+((pop(a^g)<=h?1:0)<<j),0));
    for(let P=1;P<(1<<m);P++){
      let cover=0,separate=true;
      for(let j=0;j<m;j++)if((P>>j)&1){
        if((conflict[j]&P)!==(1<<j)){separate=false;break;}
        cover|=conflict[j];
      }
      if(!separate||cover!==(1<<m)-1)continue;
      check(pop(P)*ball>=m,"maximal separated row translates cover entire orbit");maximalTranslateCovers++;
    }
  }
  vcRows++;
}
console.log(JSON.stringify({dimension:3,immuneGraphs:immune,realizableProfiles:profileCount,sharpMinima:minDefect.size,graphs:4096,laws:laws.length,products,commonProducts,
  nonuniformLawTests,compatibleCorePairs:entered,frechetBounds:lower,fullLawTests:fullLaws,
  positiveDefects:rectangleDifference,literalIndependentChoices:exactSupportChoices,spectralTailTests,approxPairTests,approxGraphs,translationEnergyTests,meanPredictionTests,forwardBallTests,basisEntropyTests,vcRows,maximalTranslateCovers,traceSauerChecks},null,2));
