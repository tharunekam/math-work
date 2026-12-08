"use strict";
const {remainingRegion}=require("./torus-fiber-caps.js");
function readModel(read) {
  const summary=read("support-and-singletons.json");
  const R=Object.fromEntries(summary.support_caps.map(row=>[row.S.join(","),[row.mode1,row.mode3]]));
  const project="../independent-triple-projections/";
  const pairs=read("pair-incidences.json"), triples=[...read(project+"seven-prime-fibers.json"),...read(project+"five-additional-fibers.json"),...read("earlier-triple-projections.json")];
  const frontiers=new Map(read(project+"seven-joint-frontiers.json").map(row=>[String(row.prime),row.phases]));
  const known={}, seen=new Set();
  for(const row of [...pairs,...triples]){
    const key=row.support.join(","), id=String(row.prime);
    if(seen.has(id))throw Error("Duplicate prime "+id);
    seen.add(id);
    if(frontiers.has(id))row.exact=frontiers.get(id);
    (known[key]??=[]).push(row);
  }
  if(Object.keys(R).length!==238||pairs.length!==123||triples.length!==22||frontiers.size!==7)throw Error("Input census mismatch");
  return {data:{R,known,singletonLoss:summary.singleton_loss},orientation:summary.orientation};
}
function upperHull(points) {
  const ordered = points.slice().sort((a,b)=>a[0]-b[0] || b[1]-a[1]);
  const valid = [];
  for (const p of ordered) {
    if (valid.length && valid[valid.length-1][0] === p[0]) continue;
    while (valid.length && valid[valid.length-1][1] <= p[1]) valid.pop();
    valid.push(p);
  }
  const hull=[];
  for(const p of valid){
    while(hull.length>=2) {
      const a=hull[hull.length-2], b=hull[hull.length-1];
      const turn=(b[0]-a[0])*(p[1]-b[1])-(b[1]-a[1])*(p[0]-b[0]);
      if(turn<0)break;
      hull.pop();
    }
    hull.push(p);
  }
  return hull;
}

function capPolygon(A,B,T) {
  const t=Math.min(T,A+B),lo=Math.max(0,t-B),hi=Math.min(t,A);
  return lo===hi?[[hi,t-hi]]:[[lo,t-lo],[hi,t-hi]];
}

function buildProblem(data,p,u,free,loss,j,exactComplement=false,multiPair=false) {
  const kfull=63, points=Array.from({length:64},()=>null);
  const supports=Array.from({length:64},(_,s)=>u.filter((_,i)=>s&(1<<i)));
  const pair=[],higher=[];
  const freeSet=new Set(free), T=u.filter(q=>!freeSet.has(q)&&(p?[7,13,29]:[7,13,19,23,29]).includes(q));
  if(T.length!==loss.length)throw Error("inconsistent loss mask");
  const grid=[new Float64Array(64),new Float64Array(64)];
  for(let h=0;h<2;h++){
    const sizes=u.map(q=>{
      const n=freeSet.has(q)?q*q-data.singletonLoss[[p,q].join(',')][h]:q;
      return n-(loss[T.indexOf(q)]===h+1?1:0);
    });
    grid[h][0]=1;
    for(let s=1;s<=63;s++){const b=s&-s;grid[h][s]=grid[h][s^b]*sizes[31-Math.clz32(b)];}
    if((!exactComplement&&256*grid[h][63]>Number.MAX_SAFE_INTEGER)||!Number.isSafeInteger(grid[h][63]))throw Error("grid requires bigger integers");
  }
  for(let s=1;s<=kfull;s++) {
    const U=supports[s];if(U.length<2)continue;
    (U.length===2?pair:higher).push(s);
    const F=U.filter(q=>freeSet.has(q)),d=F.reduce((a,q)=>a*q,1),modes=data.R[U.join(",")].slice();
    const pieces=[];
    if(F.length)for(const z of data.known[U.join(",")]??[]){
      const m=Number(z.mode===3),mask=U.reduce((n,q,i)=>n+(freeSet.has(q)?1<<i:0),0);
      let shape;
      if(z.exact){
        shape=upperHull(z.exact[j][mask-1][1].map(v=>v.slice(0,2)));
      } else {
        const max=U.length===2?(F.length===2?z.full[j]:z.partial[F[0]][j]):z.phases[j][mask-1].slice(1);
        shape=capPolygon(Math.min(d,max[0]),Math.min(d,max[1]),Math.min((m?1:2)*d,max[2]));
      }
      if(data.characteristicGeometry)shape=data.characteristicGeometry.known(z,U,d,j,shape,upperHull);
      if(--modes[m]<0)throw Error("duplicate or excessive list of known primes");
      pieces.push(shape);
    }
    const freeMask=U.reduce((mask,q,i)=>freeSet.has(q)?mask|(1<<i):mask,0);
    const residualCaps=data.mode3ResidualFiberCaps?.[U.join(",")]?.[j];
    const residualCap=residualCaps?.[freeMask]??d;
    if(!Number.isSafeInteger(residualCap)||residualCap<1||residualCap>d)throw Error("invalid residual fiber bound");
    let side=modes[0]*d+modes[1]*residualCap;
    let joint=2*modes[0]*d+modes[1]*residualCap;
    const screen=data.torusScreens?.[U.join(",")];
    if(screen&&F.length){
      const bound=remainingRegion(U,d,modes,data.known[U.join(",")]??[],screen);
      side=Math.min(side,bound.side);
      joint=Math.min(joint,bound.joint);
    }
    if(data.characteristicGeometry&&F.length){
      const v=data.characteristicGeometry.residual(U,d,modes,data.known[U.join(",")]??[],j,residualCap);
      side=Math.min(side,v.side);joint=Math.min(joint,v.joint);
    }
    let shape=capPolygon(side,side,joint);
    for(const piece of pieces)shape=upperHull(shape.flatMap(a=>piece.map(b=>[a[0]+b[0],a[1]+b[1]])));
    points[s]=shape;
    if(U.length===2&&shape.length>2&&!multiPair)throw Error("multi-vertex pair funding requires additional endpoints");
    for(const h of [0,1])if(shape.some(v=>v[h]>grid[h][s]))throw Error("capacity exceeds grid");
  }
  for(let W=1;W<64;W++)if(supports[W].length<=4){
    for(const h of [0,1]){
      let lossMax=0;
      for(const s of [...pair,...higher])if((s&W)===s)lossMax+=Math.max(...points[s].map(q=>q[h]))*grid[h][W^s];
      if(lossMax>=grid[h][W])throw Error("small complement positivity failed");
    }
  }
  return {u,free,loss,p,j,grid,points,pair,higher,supports};
}

function minimumSurvivors(caseData,k) {
  const {grid,points,pair,higher,supports}=caseData, U=63;
  const disjoint=[],perfect=[],owner=new Int16Array(64).fill(-1);
  pair.forEach((s,i)=>{owner[s]=i});
  for(let i=0;i<15;i++)for(let j=i+1;j<15;j++)if(!(pair[i]&pair[j])){
    const rest=U^pair[i]^pair[j];
    disjoint.push([i,j,rest]);
    if(owner[rest]>j)perfect.push([i,j,owner[rest]]);
  }
  const triples=higher.filter(s=>supports[s].length===3&&s<(U^s));
  const other=higher.filter(s=>supports[s].length>=4);
  const disIn=Array.from({length:64},(_,W)=>pair.map((s,i)=>[i,s]).filter(([i,s])=>(s&W)===s));
  const choices=pair.map(s=>points[s]);
  const varying=choices.map((a,i)=>a.length>1?i:-1).filter(i=>i>=0);
  const bit=new Int16Array(15).fill(-1);varying.forEach((i,k)=>{bit[i]=k});
  const count=1<<varying.length,ca=new Float64Array(15),cb=new Float64Array(15);
  const wa=new Float64Array(64),wb=new Float64Array(64);
  const ga=grid[0],gb=grid[1];
  let low=Infinity,witness=-1,clamps=0;
  const marginal=(s,v)=>v[0]*wa[s]+v[1]*wb[s];
  for(let idx=0;idx<count;idx++){
    let base=ga[U]+gb[U];
    for(let i=0;i<15;i++){
      const values=choices[i][bit[i]<0?0:(idx>>bit[i])&1],rem=U^pair[i];
      ca[i]=values[0];cb[i]=values[1];base-=ca[i]*ga[rem]+cb[i]*gb[rem];
    }
    for(const [i,j,rest] of disjoint)base+=ca[i]*ca[j]*ga[rest]+cb[i]*cb[j]*gb[rest];
    for(const [i,j,l] of perfect)base-=ca[i]*ca[j]*ca[l]+cb[i]*cb[j]*cb[l];
    for(const s of higher){
      const W=U^s;let a=ga[W],b=gb[W];
      for(const [i,t] of disIn[W]){a-=ca[i]*ga[W^t];b-=cb[i]*gb[W^t]}
      if(a<0||b<0)throw Error("negative complementary polynomial");
      wa[s]=a;wb[s]=b;
    }
    const gains=[];
    for(const s of triples){
      const t=U^s,first=points[s],second=points[t];
      const p0=first.map(v=>marginal(s,v)),p1=second.map(w=>marginal(t,w));
      const one=Math.max(...p0,...p1);
      let two=-Infinity;
      for(let i=0;i<first.length;i++)for(let j=0;j<second.length;j++) {
        const v=first[i],w=second[j],total=p0[i]+p1[j]-v[0]*w[0]-v[1]*w[1];
        if(total>two)two=total;
      }
      if(two>2*one)throw Error("invalid concavity bound");
      if(two<one)clamps++;
      gains.push(one,Math.max(0,two-one));
    }
    for(const s of other)gains.push(Math.max(...points[s].map(v=>marginal(s,v))));
    gains.sort((a,b)=>b-a);
    for(let i=0;i<k;i++)base-=gains[i];
    if(!Number.isSafeInteger(base))throw Error("unsafe integer");
    if(base<low){low=base;witness=idx}
  }
  return {N:ga[U]+gb[U],survive:low,endpoint:witness,endpoints:count,clamps};
}
function fullOrientationScenarios(U,p,C) {
  const qs=U.filter(q=>(p?[7,13,29]:[7,13,19,23,29]).includes(q));
  const rows=[];
  for(const phases of (p?[[1,4],[2,5]]:[[0,3]])){
    let r=[[]];
    for(const q of qs)r=r.flatMap(left=>C[[q,...phases].join(",")].map(a=>[...left,a]));
    for(const states of r)rows.push({phases,states});
  }
  return {qs,rows};
}

function allowedLosses(scenario,full,free) {
  const indices=full.qs.map((q,i)=>free.includes(q)?-1:i).filter(i=>i>=0);
  const opts=[[0],[1],[2],[1,2]], keys=new Set();
  for(const h of [0,1]){
    let values=[[]];for(const i of indices)values=values.flatMap(v=>opts[scenario.states[i][h]].map(t=>[...v,t]));
    for(const q of values)keys.add(q.join(","));
  }
  return Array.from(keys).sort();
}

function solveFree(data,C,p,U,free,k,build,minimum) {
  const all=fullOrientationScenarios(U,p,C),allowed=all.rows.map(s=>allowedLosses(s,all,free));
  const keys=Array.from(new Set(allowed.flat())).sort(),table={};
  const j=p?1:0;
  // Check that each eligible squared phase has the same two-dimensional local regions.
  function shapeKey(c){return JSON.stringify([Array.from(c.grid[0]),Array.from(c.grid[1]),c.points]);}
  for(const key of keys){
    const loss=key?key.split(",").map(Number):[];
    const c=build(data,p,U,free,loss,j);
    const prim=shapeKey(c);
    for(const other of (p?[2,4,5]:[3]))if(prim!==shapeKey(build(data,p,U,free,loss,other)))throw Error("phase-specific combination required");
    table[key]=minimum(c,k);
  }
  const cmp=(a,b)=>{const x=BigInt(a.survive)*BigInt(b.N)-BigInt(b.survive)*BigInt(a.N);return x>0n?1:x<0n?-1:0};
  let low=null,covered=0,which=[];
  for(let i=0;i<allowed.length;i++){
    let best=null;for(const key of allowed[i])if(best===null||cmp(table[key],best)>0)best=table[key];
    if(best.survive>0)covered++;else which.push(i);
    if(!low||cmp(best,low)<0)low=best;
  }
  return {parity:p,U,free,k,count:all.rows.length,covered,minimum:[low.survive,low.N],rows:keys.map(key=>({loss:key?key.split(",").map(Number):[],...table[key]})),uncovered:which};
}
module.exports = {readModel, buildProblem, minimumSurvivors, fullOrientationScenarios, allowedLosses, solveFree};
if (require.main === module) {
  const fs=require("node:fs"),path=require("node:path");
  const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name),"utf8"));
  const {data,orientation}=readModel(read);
  const args=process.argv.slice(2);
  if(args.length===0) {
    const c=buildProblem(data,1,[7,11,13,19,23,29],[11,13,19,29],[0],1);
    const result=minimumSurvivors(c,25);
    if(result.N!==1577669124710||result.survive!==-4381858161||result.endpoints!==32768)throw Error("Reference regression failed");
    console.log(JSON.stringify(result));
  } else {
    if(args.length!==4)throw Error("Usage: node replay-orientations.js parity comma-separated-six-spokes comma-separated-free-spokes higher-budget");
    const [p,U,free,k]=[Number(args[0]),args[1].split(",").map(Number),args[2]?args[2].split(",").map(Number):[],Number(args[3])];
    const V=[7,11,13,17,19,23,29,31];
    if(![0,1].includes(p)||U.length!==6||U.some((q,i)=>!V.includes(q)||(i&&U[i-1]>=q))||free.some(q=>!U.includes(q))||new Set(free).size!==free.length||!Number.isInteger(k)||k<0||k>42)throw Error("Unsupported instance");
    console.log(JSON.stringify(solveFree(data,orientation,p,U,free,k,buildProblem,minimumSurvivors)));
  }
}

module.exports.upperHull=upperHull;
