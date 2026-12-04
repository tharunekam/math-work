"use strict";
/*
Exact finite diagnostic for Gaussian divisor grids, r=1,...,4.
Run: node check_gaussian_divisor_grids.js > gaussian-divisor-grids.json
Every reported palette enumerates the complete cross product, or is obtained
by the exactly equivalent binary-span/Walsh transform explained below.
No floating-point approximation is used for coordinates, squared distances,
partitions, color multiplicities, or counts. Decimal ratios are display only.
*/

const GENERATORS = [[2,1],[3,2],[4,1],[5,2]];
function gaussianMul(z,w) {
 return [z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]];
}
function gaussianRotate(z,u) {
 return u===0?z:u===1?[-z[1],z[0]]:u===2?[-z[0],-z[1]]:[z[1],-z[0]];
}
function binaryParity(v) {
 v^=v>>>16;v^=v>>>8;v^=v>>>4;v&=15;return (0x6996>>>v)&1;
}
function makeDivisorGrid(r,unitCode=0) {
 let points=[[1,0]];
 for(let j=0;j<r;j++){
  const pi=gaussianRotate(GENERATORS[j],(unitCode>>>(2*j))&3);
  const p=pi[0]*pi[0]+pi[1]*pi[1];
  const factors=[[1,0],pi,[pi[0],-pi[1]],[p,0]],next=[];
  for(const factor of factors)for(const z of points)next.push(gaussianMul(z,factor));
  points=next;
 }
 if(points.length!==4**r||new Set(points.map(z=>z.join(","))).size!==4**r)
  throw Error("grid point collision");
 return points;
}
function completePalette(A,B) {
 if(A.length!==B.length)throw Error("unbalanced masks");
 const setA=new Set(A.map(z=>z.join(",")));
 if(setA.size!==A.length||new Set(B.map(z=>z.join(","))).size!==B.length)
  throw Error("duplicate point");
 if(B.some(z=>setA.has(z.join(","))))throw Error("masks intersect");
 const distances=new Set();
 for(const z of A)for(const w of B){
  const x=z[0]-w[0],y=z[1]-w[1],d=x*x+y*y;
  if(!Number.isSafeInteger(d)||d<=0)throw Error("unsafe distance");
  distances.add(d);
 }
 return [...distances].sort((a,b)=>a-b);
}
function baseline(r) {
 const points=makeDivisorGrid(r),N=points.length,allLinearCuts=[];
 let bestLinear=null;
 for(let mask=1;mask<N;mask++){
  const A=[],B=[];
  for(let i=0;i<N;i++)(binaryParity(mask&i)?B:A).push(i);
  const palette=completePalette(A.map(i=>points[i]),B.map(i=>points[i]));
  const row={mask,k:palette.length,n:N/2,ratio:palette.length/(N/2)};
  allLinearCuts.push(row);
  if(!bestLinear||row.k<bestLinear.k)bestLinear={...row,A,B,palette};
 }
 const P=GENERATORS.slice(0,r).reduce((prod,z)=>prod*(z[0]*z[0]+z[1]*z[1]),1);
 const norm=z=>z[0]*z[0]+z[1]*z[1],geometric=[];
 for(const [name,A,B] of [
  ["conjugate_half",points.filter(z=>z[1]>0),points.filter(z=>z[1]<0)],
  ["inner_outer",points.filter(z=>norm(z)<P),points.filter(z=>norm(z)>P)]
 ]){
  const palette=completePalette(A,B);
  geometric.push({name,n:A.length,k:palette.length,balanced:A.length===B.length});
 }
 return {r,N,primes:GENERATORS.slice(0,r),bestLinear,allLinearCuts,geometric,points};
}
function cosetFamilies(r) {
 const points=makeDivisorGrid(r),rows=[];
 const build=factorsFor=>{
  let out=[[1,0]];
  for(let j=0;j<r;j++){
   const pi=GENERATORS[j],p=pi[0]*pi[0]+pi[1]*pi[1],next=[];
   for(const f of factorsFor(pi,p))for(const z of out)next.push(gaussianMul(z,f));
   out=next;
  }
  return out;
 };
 const H=build(pi=>[[1,0],pi]);
 const shell=build(pi=>[pi,[pi[0],-pi[1]]]);
 const real=build((pi,p)=>[[1,0],[p,0]]);
 const conjH=H.map(z=>[z[0],-z[1]]);
 const HS=new Set(H.map(z=>z.join(","))),CS=new Set(conjH.map(z=>z.join(",")));
 const add=(name,A,B)=>{
  const palette=completePalette(A,B);
  rows.push({name,n:A.length,k:palette.length,ratio:palette.length/A.length});
 };
 add("S_vs_iS",points,points.map(z=>[-z[1],z[0]]));
 add("S_vs_minusS",points,points.map(z=>[-z[0],-z[1]]));
 add("H_vs_iH",H,H.map(z=>[-z[1],z[0]]));
 add("H_vs_minusH",H,H.map(z=>[-z[0],-z[1]]));
 add("H_vs_conjugateH_remove_intersection",H.filter(z=>!CS.has(z.join(","))),conjH.filter(z=>!HS.has(z.join(","))));
 add("shell_vs_iShell",shell,shell.map(z=>[-z[1],z[0]]));
 add("shell_vs_minusShell",shell,shell.map(z=>[-z[0],-z[1]]));
 add("shell_vs_real_divisors",shell,real);
 const allOnePrimeDistinctChoices=[];
 let bestOnePrimeDistinctChoice=null;
 for(let j=0;j<r;j++)for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
  const A=points.filter((z,i)=>((i>>>(2*j))&3)===a);
  const B=points.filter((z,i)=>((i>>>(2*j))&3)===b);
  const palette=completePalette(A,B),row={j,choiceA:a,choiceB:b,n:A.length,k:palette.length,ratio:palette.length/A.length};
  allOnePrimeDistinctChoices.push(row);
  if(!bestOnePrimeDistinctChoice||row.k<bestOnePrimeDistinctChoice.k)bestOnePrimeDistinctChoice=row;
 }
 allOnePrimeDistinctChoices.sort((a,b)=>a.k-b.k);
 return {r,rows,bestOnePrimeDistinctChoice,allOnePrimeDistinctChoices};
}
function exhaustiveAllR2Units() {
 const rows=[];let globalBest=null;
 for(let code=0;code<16;code++){
  const points=makeDivisorGrid(2,code);
  const d=Array.from({length:16},()=>Array(16).fill(0));
  for(let i=0;i<16;i++)for(let j=i+1;j<16;j++){
   const dx=points[i][0]-points[j][0],dy=points[i][1]-points[j][1],ds=dx*dx+dy*dy;
   if(!Number.isSafeInteger(ds)||ds<=0)throw Error("unsafe distance");
   d[i][j]=d[j][i]=ds;
  }
  let count=0,best={k:Infinity};
  const visit=A=>{
   const aset=new Set(A),B=[];
   for(let i=0;i<16;i++)if(!aset.has(i))B.push(i);
   const paletteSet=new Set();for(const i of A)for(const j of B)paletteSet.add(d[i][j]);
   count++;
   if(paletteSet.size<best.k)best={k:paletteSet.size,n:8,A:[...A],B,palette:[...paletteSet].sort((a,b)=>a-b)};
  };
  const rec=(start,remaining,A)=>{
   if(!remaining){visit(A);return;}
   for(let i=start;i<=16-remaining;i++){A.push(i);rec(i+1,remaining-1,A);A.pop();}
  };
  rec(1,7,[0]); // Identifies complementary cuts by requiring index 0 in A.
  if(count!==6435)throw Error("partition enumeration count");
  const row={unitCode:code,unitDigits:[code&3,(code>>>2)&3],partitions:count,best};
  rows.push(row);
  if(!globalBest||best.k<globalBest.k)globalBest={...row,...best,points};
 }
 return {status:"COMPLETE_ALL_BALANCED_CUTS_AND_UNIT_CHOICES_AT_R2",unitVariants:16,cutsPerVariant:6435,totalCuts:102960,globalBest,rows};
}

function runUnitVariants(r) {
  const primeGenerators = [[2,1],[3,2],[4,1],[5,2]];
  const N=4**r, dimension=2*r, totalPairs=N*(N-1)/2;
  const mul=(z,w)=>[z[0]*w[0]-z[1]*w[1],z[0]*w[1]+z[1]*w[0]];
  const rot=(z,u)=>u===0?z:u===1?[-z[1],z[0]]:u===2?[-z[0],-z[1]]:[z[1],-z[0]];
  const parity=v=>{v^=v>>>16;v^=v>>>8;v^=v>>>4;v&=15;return (0x6996>>>v)&1;};
  const makePoints=unitCode=>{
    let points=[[1,0]], digits=[];
    for(let j=0;j<r;j++){
      const u=(unitCode>>>(2*j))&3;
      digits.push(u);
      const pi=rot(primeGenerators[j],u), p=pi[0]*pi[0]+pi[1]*pi[1];
      const factors=[[1,0],pi,[pi[0],-pi[1]],[p,0]], next=[];
      for(const factor of factors)for(const z of points)next.push(mul(z,factor));
      points=next;
    }
    if(new Set(points.map(z=>z.join(","))).size!==N)throw Error("point collision");
    return {points,unitDigits:digits};
  };
  const variants=[];
  let best=null, checkedPairs=0;
  for(let unitCode=0;unitCode<N;unitCode++){
    const {points,unitDigits}=makePoints(unitCode);
    // For each distance, span over F_2 of all index XORs realizing it.
    const colorBasis=new Map();
    for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
      const dx=points[i][0]-points[j][0],dy=points[i][1]-points[j][1];
      const distance=dx*dx+dy*dy;
      if(!Number.isSafeInteger(distance)||distance<=0)throw Error("unsafe squared distance");
      let basis=colorBasis.get(distance);
      if(basis===undefined){basis=new Uint16Array(dimension);colorBasis.set(distance,basis);}
      let v=i^j;
      for(let bit=dimension-1;bit>=0&&v;bit--){
        if(!(v&(1<<bit)))continue;
        if(basis[bit])v^=basis[bit];else{basis[bit]=v;break;}
      }
      checkedPairs++;
    }
    // FWT of N/|L| times each color-span indicator counts absent colors exactly.
    const weights=new Int32Array(N);
    for(const basis of colorBasis.values()){
      const span=[0];
      for(const b of basis)if(b){const len=span.length;for(let j=0;j<len;j++)span.push(span[j]^b);}
      const increment=N/span.length;
      if(!Number.isInteger(increment))throw Error("invalid binary span size");
      for(const v of span)weights[v]+=increment;
    }
    for(let width=1;width<N;width*=2)
      for(let start=0;start<N;start+=2*width)
        for(let j=0;j<width;j++){
          const x=weights[start+j],y=weights[start+j+width];
          weights[start+j]=x+y;weights[start+j+width]=x-y;
        }
    const counts=[];
    let bestMask=1,bestK=Infinity;
    for(let mask=1;mask<N;mask++){
      if(weights[mask]%N)throw Error("nonintegral absent-color count");
      const k=colorBasis.size-weights[mask]/N;
      if(k<1||k>N*N/4)throw Error("invalid cross count");
      counts.push(k);
      if(k<bestK){bestK=k;bestMask=mask;}
    }
    // Direct full cross enumeration for each variant's winning mask.
    const A=[],B=[];
    for(let i=0;i<N;i++)(parity(i&bestMask)?B:A).push(i);
    const direct=new Set();
    for(const i of A)for(const j of B){
      const dx=points[i][0]-points[j][0],dy=points[i][1]-points[j][1];
      direct.add(dx*dx+dy*dy);
    }
    if(A.length!==N/2||B.length!==N/2||direct.size!==bestK)throw Error("FWT/direct mismatch");
    const row={unitCode,unitDigits,bestMask,n:N/2,k:bestK,allNonzeroLinearCutCounts:counts};
    variants.push(row);
    if(best===null||bestK<best.k)best={...row,points,A,B,palette:[...direct].sort((a,b)=>a-b)};
  }
  if(checkedPairs!==N*totalPairs)throw Error("pair enumeration mismatch");
  return {
    status:"COMPLETE_ALL_UNIT_GENERATORS_AND_NONZERO_LINEAR_CUTS",
    r,N,unitVariants:N,linearCutsPerVariant:N-1,
    totalCuts:N*(N-1),checkedUnorderedPairs:checkedPairs,
    best,variants
  };
}
function improveFixedGrid(points,initialA,maxAccepted=64) {
 const N=points.length,labels=new Uint8Array(N).fill(1);
 for(const i of initialA)labels[i]=0;
 if(initialA.length*2!==N||new Set(initialA).size!==initialA.length)throw Error("unbalanced start");
 const colorMap=new Map(),distances=[];
 const colorRows=Array.from({length:N},()=>new Int32Array(N));
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++){
  const dx=points[i][0]-points[j][0],dy=points[i][1]-points[j][1],d=dx*dx+dy*dy;
  if(!Number.isSafeInteger(d)||d<=0)throw Error("bad distance");
  let id=colorMap.get(d);
  if(id===undefined){id=distances.length;colorMap.set(d,id);distances.push(d);}
  colorRows[i][j]=colorRows[j][i]=id;
 }
 const ct=new Int32Array(distances.length);
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)if(labels[i]!==labels[j])ct[colorRows[i][j]]++;
 let k=ct.reduce((sum,n)=>sum+(n>0),0),initialK=k,neighborEvaluations=0;
 const delta=new Int32Array(distances.length),marked=new Uint8Array(distances.length);
 function changes(a,b){
  const touched=[];
  function add(id,v){if(!marked[id]){marked[id]=1;touched.push(id);}delta[id]+=v;}
  for(let j=0;j<N;j++)if(j!==a&&j!==b){
   const sign=1-2*labels[j];add(colorRows[a][j],sign);add(colorRows[b][j],-sign);
  }
  return touched;
 }
 function clear(touched){for(const id of touched){delta[id]=0;marked[id]=0;}}
 const accepted=[];
 let status="ACCEPTED_MOVE_CAP_REACHED";
 for(let step=0;step<=maxAccepted;step++){
  let bestChange=0,bestPair=null;
  for(let a=0;a<N;a++)if(labels[a]===0)for(let b=0;b<N;b++)if(labels[b]===1){
   const touched=changes(a,b);let change=0;
   for(const id of touched){if(ct[id]+delta[id]<0)throw Error("negative multiplicity");change+=(ct[id]+delta[id]>0)-(ct[id]>0);}
   neighborEvaluations++;clear(touched);
   if(change<bestChange){bestChange=change;bestPair=[a,b];}
  }
  if(bestPair===null){status="COMPLETE_NO_IMPROVING_SINGLE_BALANCED_SWAP";break;}
  if(step===maxAccepted)break;
  const [a,b]=bestPair,touched=changes(a,b);
  for(const id of touched)ct[id]+=delta[id];
  clear(touched);labels[a]=1;labels[b]=0;k+=bestChange;
  accepted.push({swap:[a,b],k});
 }
 const A=[],B=[];for(let i=0;i<N;i++)(labels[i]?B:A).push(i);
 const palette=new Set();
 for(const a of A)for(const b of B)palette.add(distances[colorRows[a][b]]);
 if(palette.size!==k)throw Error("final direct recount mismatch");
 return {status,n:N/2,initialK,k,ratio:k/(N/2),maxAccepted,neighborEvaluations,accepted,A,B,palette:[...palette].sort((a,b)=>a-b)};
}

function runGaussianDivisorDiagnostic() {
 const baselines=[],cosets=[],unitVariants=[];
 for(let r=1;r<=4;r++){
  const b=baseline(r),u=runUnitVariants(r);
  for(const row of b.allLinearCuts)
   if(row.k!==u.variants[0].allNonzeroLinearCutCounts[row.mask-1])
    throw Error("direct/FWT baseline disagreement");
  baselines.push(b);cosets.push(cosetFamilies(r));unitVariants.push(u);
 }
 const exhaustiveR2=exhaustiveAllR2Units(),swapChecks=[];
 for(const r of [3,4]){
  const b=baselines[r-1],u=unitVariants[r-1].best;
  for(const [name,points,A] of [
   ["standard_generators",b.points,b.bestLinear.A],
   ["optimized_unit_generators",u.points,u.A]
  ])swapChecks.push({r,name,points,...improveFixedGrid(points,A,64)});
 }
 if(cosets.some(z=>z.rows.find(w=>w.name==="shell_vs_minusShell").k!==(3**z.r+1)/2))
  throw Error("shell formula disagreement");
 return {
  version:1,
  arithmetic:"Exact safe integers for coordinates/distances; exact integer FWT; decimal ratios display only",
  scope:"Specified split primes 5,13,17,29. Complete stated finite searches; no global optimum claim for r=3,4.",
  primeGenerators:GENERATORS,
  baselines,cosets,unitVariants,exhaustiveR2,swapChecks
 };
}
if(typeof module!=="undefined"&&typeof require!=="undefined"&&require.main===module)
 process.stdout.write(JSON.stringify(runGaussianDivisorDiagnostic())+"\n");
