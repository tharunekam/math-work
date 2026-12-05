import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";

function check2039(guard, trace) {
  const ensure=(test,message)=>{if(!test)throw Error(message)};
  const adjacency=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map(m=>Number(m[2]));
  const vertices=Array.from({length:13},(_,i)=>i).filter(i=>(2039>>i)&1);
  const adjacent=(i,j)=>(adjacency[i]>>j)&1;
  const edges=vertices.flatMap(i=>vertices.filter(j=>j>i&&adjacent(i,j)).map(j=>[i,j]));
  ensure(vertices.length===10&&edges.length===17,"wrong original face");
  const orbits=[[0,1],[2,4],[5,8],[6,7,9,10]],cl=i=>orbits.findIndex(o=>o.includes(i));
  const automorphisms=[];
  function extend(images) {
    if(images.length===10){automorphisms.push(images);return}
    const v=vertices[images.length];
    for(const u of vertices){
      if(images.includes(u))continue;
      if(vertices.reduce((a,z)=>a+adjacent(u,z),0)!==vertices.reduce((a,z)=>a+adjacent(v,z),0))continue;
      if(images.some((x,i)=>adjacent(u,x)!==adjacent(v,vertices[i])))continue;
      extend([...images,u]);
    }
  }
  extend([]);
  ensure(automorphisms.length===4,"wrong automorphism order");
  vertices.forEach((v,i)=>ensure(orbits[cl(v)].every(j=>automorphisms.some(a=>a[i]===j))&&
    automorphisms.every(a=>orbits[cl(v)].includes(a[i])),"wrong orbit"));
  const sum=a=>a.reduce((u,b)=>u+b,0n),abs=n=>n<0n?-n:n;
  const biform=(x,y)=>sum(edges.map(([i,j])=>x[i]*y[j]+x[j]*y[i]));
  function selector(w,den,full,pivot,requireFeasible) {
    ensure((full&2039)===full&&vertices.includes(pivot)&&!((full>>pivot)&1),"policy mask and pivot");
    const x=Array(13).fill(0n);for(const i of vertices)if((full>>i)&1)x[i]=w[cl(i)];
    x[pivot]=den/2n-sum(x);
    if(requireFeasible)ensure(x[pivot]>=0n&&x[pivot]<=w[cl(pivot)],"infeasible physical half");
    return x;
  }
  const currentPolicies=[[1158,0],[561,6],[880,0],[1731,2],[304,2]];
  const expectedGradients=[[1,2,0],[-1,1,-1],[-2,-2,-2],[3,3,0],[-1,-4,0]].map(a=>a.map(BigInt));
  const base=[2n,2n,1n,0n],directions=[[-1n,1n,0n,0n],[-1n,0n,1n,0n],[-2n,0n,0n,1n]];
  const gradients=[],capacity=[],quadratic=[];
  for(let k=0;k<currentPolicies.length;k++) {
    const [f,p]=currentPolicies[k],x=selector(base,10n,f,p,true),cx=x[p],cap=base[cl(p)];
    const L=directions.map(t=>{
      const v=selector(t,0n,f,p,false);
      return v;
    });
    const g=L.map(t=>biform(x,t)),mat=L.flatMap(u=>L.map(v=>biform(u,v)));
    ensure(biform(x,x)===4n&&g.every((v,i)=>v===expectedGradients[k][i]),"active cost or gradient mismatch");
    ensure(mat.every(v=>abs(v)<=8n),"quadratic remainder exceeds 4 times squared L1");
    for(const [at,sl] of [[cx,L.map(v=>v[p])],[cap-cx,L.map((v,j)=>directions[j][cl(p)]-v[p])]]) {
      if(at===0n)ensure(sl[0]===0n&&sl[1]===0n&&sl[2]>=0n,"one-sided capacity not guaranteed");
      else ensure(sl.every(v=>abs(v)<=16n*at),"local capacity margin");
    }
    gradients.push(g.map(Number));quadratic.push(mat.map(Number));capacity.push([Number(cx),Number(cap-cx)]);
  }
  const mixtures=[
    [[0,2,3],[0,8,7],15],
    [[2,3,4],[16,19,10],45],
    [[0,1,2],[8,1,6],15],
    [[0,2,3],[0,10,5],15]
  ];
  const signs=[[-1,-1],[-1,1],[1,-1],[1,1]];
  mixtures.forEach(([indices,weights,den],j)=>{
    ensure(weights.reduce((a,b)=>a+b,0)===den&&weights.every(t=>t>=0),"wrong convex gradient weights");
    const G=[0,1,2].map(t=>indices.reduce((s,i,k)=>s+weights[k]*gradients[i][t],0));
    ensure(3*G[0]===-den*signs[j][0]&&3*G[1]===-den*signs[j][1]&&3*G[2]<=-den,"wrong local dual inequality");
  });

  // Verify the full three-dimensional parameter simplex using common-denominator arithmetic.
  const N=1n<<32n,mult=orbits.map(g=>BigInt(g.length)),corners=orbits.map((_,i)=>orbits.map((o,j)=>i===j?N/BigInt(o.length):0n));
  const pending=[{v:corners,depth:0}],counts={S:0,I:0,P:0,L:0,T:0},V=[0,1,2,3];
  let maxDepth=0,area=0n,polarTests=0;
  for(const [op,...fields] of trace){
    ensure(pending.length&&Object.hasOwn(counts,op),"invalid decision");counts[op]++;
    const {v,depth}=pending.pop();maxDepth=Math.max(maxDepth,depth);
    ensure(v.every(w=>sum(w.map((x,i)=>x*mult[i]))===N&&w.every(x=>x>=0n)),"incorrect probability vector");
    if(op==="S"){
      const [i,j]=fields;ensure(fields.length===2&&0<=i&&i<j&&j<4&&depth<29,"invalid bisection");
      const m=v[i].map((x,k)=>{const u=x+v[j][k];ensure(u%2n===0n,"dyadic precision");return u/2n});
      const left=v.slice(),right=v.slice();left[i]=m;right[j]=m;
      pending.push({v:right,depth:depth+1},{v:left,depth:depth+1});continue;
    }
    area+=1n<<BigInt(29-depth);
    if(op==="L"){
      ensure(!fields.length&&v.every(w=>16n*(abs(10n*w[1]-2n*N)+abs(10n*w[2]-N)+10n*w[3])<=N),"local neighborhood");
      continue;
    }
    if(op==="I"){
      const f=fields[0];ensure(Number.isInteger(f)&&f>=0&&f<1024,"invalid local independent mask");
      const stable=vertices.filter((_,i)=>(f>>i)&1);
      ensure(stable.every(i=>stable.every(j=>!adjacent(i,j)))&&v.every(w=>2n*sum(stable.map(i=>w[cl(i)]))>=N),"independent half");
      continue;
    }
    ensure(fields.length===2,"missing original mask and pivot");
    if(op==="P"){
      const x=v.map(w=>selector(w,N,...fields,true));
      for(let i=0;i<4;i++)for(let j=0;j<=i;j++){
        polarTests++;ensure(25n*biform(x[i],x[j])<N*N,"nonstrict mixed coefficient");
      }
      continue;
    }
    const center=V.map(i=>sum(v.map(w=>w[i]))),den=4n*N,x=selector(center,den,...fields,true);
    const rad=v.map(w=>sum(w.map((a,i)=>mult[i]*abs(4n*a-center[i])))).reduce((a,b)=>a>b?a:b);
    ensure(25n*(biform(x,x)+2n*N*rad)<den*den,"nonstrict transfer leaf");
  }
  ensure(!pending.length&&area===1n<<29n&&counts.S+1===counts.P+counts.I+counts.T+counts.L,"incomplete simplex");
  return {mask:2039,originalEdges:edges.length,automorphisms:automorphisms.length,orbits,nodes:trace.length,maxDepth,counts,
          polarizedInequalities:polarTests,normalizedSimplexVolume:"1",localPolicies:currentPolicies,localGradients:gradients,
          twiceLocalQuadraticMatrices:quadratic,capAtCenter:capacity,orthantDualMixtures:mixtures,sharpEnergy:"1/50",
          onlyInvariantMaximizer:["1/5","1/5","1/10","0"]};
}

function checkStructure(guard) {
  const ensure=(b,msg)=>{if(!b)throw Error(msg)};
  const masks=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map(m=>+m[2]);
  const edge=(i,j)=>(masks[i]>>j)&1, independent=S=>S.every(i=>S.every(j=>!edge(i,j)));
  const U=[0,4,6,9], V=[1,2,7,10], E=[5,8];
  ensure([U,V,E].every(independent),"failed independent groups");
  const neighborhoods = [U,V].map(S=>E.map(i=>S.filter(j=>edge(i,j))));
  ensure(JSON.stringify(neighborhoods)===JSON.stringify([[[0,6],[0,9]],[[1,10],[1,7]]]),"incorrect filling costs");
  const boundary=[0,2,4,1,5];
  ensure(boundary.every((i,k)=>boundary.every((j,l)=>edge(i,j)===+([1,4].includes(Math.abs(k-l))))),"boundary cycle");
  ensure(boundary.every(i=>edge(5,i)===edge(8,i))&&!edge(5,8),"boundary twin incidence");
  let least=999, extremeCount=0;
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)for(let k=0;k<5;k++){
    if(k===i||k===j)continue;const x=boundary.map((_,l)=>i===l||j===l?2:k===l?1:0);
    const cost=boundary.reduce((a,v,t)=>a+boundary.slice(t+1).reduce((s,u,h)=>s+edge(v,u)*x[t]*x[t+1+h],0),0);
    least=Math.min(least,cost);extremeCount++;
  }
  ensure(extremeCount===30&&least===2,"uniform C5 boundary minimum");
  return {independentClasses:[U,V,E],fillNeighbors:neighborhoods,boundaryC5:boundary,
    boundaryTwin:8,extremeHalfCount:extremeCount,boundaryMinimumAtScale100:least};
}

const read=(p)=>readFileSync(new URL(p,import.meta.url),"utf8");
const hash=s=>createHash("sha256").update(s).digest("hex");
const guard=read("../../c00-sharpness/C00PrimitiveGuard.lean"), trace=read("subdivision.json");
if(hash(guard)!=="680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b"||hash(trace)!=="86691f815f3a85ae712d6bbf32784006ecc6bd2b5eb989851b28ead7ed037e80")throw Error("fixed input SHA256 mismatch");
const report={guardSHA256:hash(guard),subdivisionSHA256:hash(trace),invariant:check2039(guard,JSON.parse(trace)),unrestrictedStructure:checkStructure(guard)};
console.log(JSON.stringify(report,null,2));
