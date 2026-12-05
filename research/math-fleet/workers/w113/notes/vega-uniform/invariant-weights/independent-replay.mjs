import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

// Every vertex uses a common 2^32 denominator throughout the partition. A leaf
// at depth d has normalized volume 2^-d. B(x,y) is the sum over ordered edges.
function independentTetrahedron(guard,trace) {
  const check=(q,message)=>{
    if(!q)throw Error(message)
  };
  const rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map(a=>[Number(a[1]),Number(a[2])]);
  const V=Array.from({length:13},(_,i)=>i),at=(r,i)=>(r>>i)&1,edges=V.flatMap(u=>V.filter(v=>v>u&&at(rows[u][1],v)).map(v=>[u,v]));
  check(rows.length===13&&rows.every(([i,r],j)=>i===j&&at(r,i)===0&&V.every(k=>at(r,k)===at(rows[k][1],i)))&&edges.length===28,"guard");
  const deg=V.map(i=>V.reduce((v,k)=>v+at(rows[i][1],k),0)),order=V.slice().sort((a,b)=>deg[b]-deg[a]||a-b),orbit=V.map(i=>new Set([i])),image=Array(13).fill(-1);
  let auto=0;
  function permute(i,used){
    if(i===13){
      auto++;
      V.forEach(k=>orbit[k].add(image[k]));
      return
    }
    const u=order[i];
    for(const v of V){
      if(at(used,v)||deg[u]!==deg[v])continue;
      if(order.slice(0,i).some(k=>at(rows[k][1],u)!==at(rows[image[k]][1],v)))continue;
      image[u]=v;
      permute(i+1,used|(1<<v));
      image[u]=-1
    }
  }
  permute(0,0);
  const unique=[],type=[];
  for(const i of V){
    const group=[...orbit[i]].sort((a,b)=>a-b);
    if(group[0]===i)unique.push(group);
    type[i]=unique.findIndex(w=>w.includes(i))
  }
  check(auto===8&&unique.length===4&&type.every(x=>x>=0),"automorphism generators");
  const N=1n<<32n,depthCap=30,full=1n<<BigInt(depthCap),sums=x=>x.reduce((a,b)=>a+b,0n),abs=x=>x<0n?-x:x;
  // The initial tetrahedron concentrates mass on one automorphism orbit at a time.
  const A=unique.map((_,k)=>V.map(i=>type[i]===k?N/BigInt(unique[k].length):0n));
  const chooser=(w,den,mask,p)=>{
    check(Number.isInteger(mask)&&mask>=0&&mask<8192&&p>=0&&p<13&&Number.isInteger(p)&&!at(mask,p),"basis selector");
    const x=w.map((a,i)=>at(mask,i)?a:0n);
    x[p]=den/2n-sums(x);
    check(x[p]>=0n&&x[p]<=w[p]&&sums(x)*2n===den,"half capacity");
    return x
  };
  const B=(x,y)=>sums(edges.map(([u,v])=>x[u]*y[v]+x[v]*y[u]));
  const statistics={S:0,I:0,P:0,T:0,A:0};
  let mass=0n,highest=0,polarized=0,centers=0,count=0;
  const open=[{points:A,depth:0}];
  for(const node of trace){
    const state=open.pop();
    check(!!state,"surplus decision");
    const {points,depth}=state,[kind,...fields]=node;
    check(Object.hasOwn(statistics,kind)&&points.every(w=>sums(w)===N&&w.every(a=>a>=0n)),"normalized vertex");
    statistics[kind]++;
    count++;
    highest=Math.max(highest,depth);
    if(kind==="S"){
      const [i,j]=fields;
      check(fields.length===2&&Number.isInteger(i)&&Number.isInteger(j)&&i>=0&&i<j&&j<4&&depth<depthCap,"edge split");
      const mid=points[i].map((x,k)=>{
        const z=x+points[j][k];
        check(z%2n===0n,"dyadic precision");
        return z/2n
      });
      const first=points.slice(),second=points.slice();
      first[i]=mid;
      second[j]=mid;
      open.push({points:second,depth:depth+1},{points:first,depth:depth+1});
      continue
    }
    mass+=full>>BigInt(depth);
    if(kind==="I"){
      const [f]=fields;
      check(fields.length===1&&Number.isInteger(f)&&f>=0&&f<8192&&edges.every(([i,j])=>!(at(f,i)&&at(f,j)))&&points.every(w=>2n*sums(w.filter((_,i)=>at(f,i)))>=N),"independent closed half");
      continue
    }
    if(kind==="A"){
      check(fields.length===0,"analytic data");
      for(const w of points){
        chooser(w,N,368,9);
        chooser(w,N,428,10)
      }
      continue
    }
    check(fields.length===2,"original policy leaf data");
    if(kind==="P"){
      const x=points.map(w=>chooser(w,N,...fields));
      for(let i=0;i<4;i++)for(let j=i;j<4;j++){
        check(80n*B(x[i],x[j])<3n*N*N,"non-strict Bernstein coefficient");
        polarized++
      }
      continue
    }
    // The centroid is stored at denominator 4N. The additional energy bound is half the TV distance.
    const center=V.map(k=>sums(points.map(w=>w[k]))),den=4n*N,best=chooser(center,den,...fields);
    const variation=points.map(w=>sums(V.map(i=>abs(4n*w[i]-center[i])))).reduce((a,b)=>a>b?a:b),twiceCost=B(best,best);
    check(80n*(twiceCost+2n*N*variation)<3n*den*den,"centroid transfer at total variation");
    centers++;
  }
  check(open.length===0&&mass===full&&statistics.S+1===statistics.A+statistics.I+statistics.T+statistics.P,"incomplete certified cover");
  // Formal evaluations of the two policies on the mass hyperplane, using six independent coefficient pairs and the four diagonal values.
  const extended=(w,mask,p)=>{
    const x=w.map((u,k)=>at(mask,k)?u:0n);
    x[p]=N/2n-sums(x);
    return x
  };
  const polynomial=(w)=>{
    const a=w[unique[0][0]],b=w[unique[1][0]],c=w[unique[2][0]],d=w[unique[3][0]],xe=extended(w,368,9),ye=extended(w,428,10);
    check(B(xe,xe)===2n*d*(N/2n-c-2n*d)&&B(ye,ye)===2n*d*(N/2n-a-b-2n*d),"symbolic candidate coefficients");
    check(160n*(B(xe,xe)+4n*B(ye,ye))===30n*N*N-1920n*(d-N/8n)**2n,"quadratic identity")
  };
  for(let i=0;i<4;i++)for(let j=i;j<4;j++)polynomial(A[i].map((x,k)=>(x+A[j][k])/2n));
  return {totalOriginalEdges:edges.length,automorphisms:auto,orbits:unique,visited:count,maxDepth:highest,counts:statistics,mixedComparisons:polarized,totalVariationComparisons:centers,normalizedTetrahedralVolume:"1",symbolicPolynomialControlPoints:10};
}

// Enumerate the feasible original endpoint selectors. All comparisons involving
// the switch parameter take place in the ordered field of rationals adjoined sqrt(29).
function independentEnvelope(guard,which) {
  const V=Array.from({length:13},(_,i)=>i),rows=[...guard.match(/def rowMask[\s\S]*?\| _ => 0/)[0].matchAll(/\| (\d+) => (\d+)/g)].map(z=>+z[2]),edges=V.flatMap(i=>V.filter(j=>j>i&&((rows[i]>>>j)&1)).map(j=>[i,j]));
  const ok=(q,m)=>{
    if(!q)throw Error(m)
  },sqrt29=29n,sgn=a=>a<0n?-1:a>0n?1:0,abs=a=>a<0n?-a:a;
  const sign=(r,k)=>{
    if(!k)return sgn(r);
    if(!r)return sgn(k);
    if(sgn(r)===sgn(k))return sgn(r);
    const cr=r*r-sqrt29*k*k;
    return sgn(cr)===0?0:sgn(cr)>0?sgn(r):sgn(k)
  };
  const q=(r,k=0,d=1)=>{
    r=BigInt(r);
    k=BigInt(k);
    d=BigInt(d);
    ok(d!==0n,"division by zero");
    return d<0n?[-r,-k,-d]:[r,k,d]
  };
  const compare=([r,k,d],[s,l,e])=>sign(r*e-s*d,k*e-l*d),max=(a,b)=>compare(a,b)<0?b:a,min=(a,b)=>compare(a,b)>0?b:a;
  const evalPoly=(p,[r,k,d])=>{
    const [c,b,a]=p.map(BigInt);
    return sign(c*d*d+b*r*d+a*(r*r+sqrt29*k*k),b*k*d+2n*a*r*k)
  };
  const zero=q(0),one=q(1),theta=q(-5,1,4);
  const breaks=which==="max"?[zero,theta,q(1,0,4),q(1,0,2),one]:[zero,q(2,0,5),one];
  const formulas=which==="max"?[[30,0,0],[34,-40,-16],[26,-8,-16],[26,-16,0]]:[[88,8,0],[104,-32,0]];
  const type=[0,1,1,0,2,3,3,1,3,3,1,0,0],base=which==="max"?type.map(i=>[0,4,4,5][i]):[2,6,6,2,6,8,8,6,8,8,6,2,2],slope=which==="max"?type.map(i=>[4,-4,0,0][i]):[-2,1,1,-2,4,0,0,1,0,0,1,-2,-2],H=which==="max"?20:35;
  const bound=(lo,hi,A,B)=>{
    if(B===0)return A>=0?[lo,hi]:null;
    const t=q(-A,0,B);
    if(B>0)lo=max(t,lo);
    else hi=min(t,hi);
    return compare(lo,hi)<=0?[lo,hi]:null
  };
  const sum=a=>a.reduce((x,y)=>x+y,0),vlen=1<<V.length,identical=formulas.map(()=>[]);
  let enumerated=0,feasible=0,intersections=0,interior=0;
  for(let mask=0;mask<vlen;mask++){
    const f=V.filter(k=>(mask>>k)&1),fp=V.filter(k=>!((mask>>k)&1)),c=V.map(i=>(mask>>i)&1?base[i]:0),l=V.map(i=>(mask>>i)&1?slope[i]:0),cRes=H-sum(c),lRes=-sum(l);
    for(const pivot of fp){
      enumerated++;
      const halfBound=bound(zero,one,cRes,lRes);
      if(!halfBound)continue;
      const interval=bound(...halfBound,base[pivot]-cRes,slope[pivot]-lRes);
      if(!interval)continue;
      feasible++;
      c[pivot]=cRes;
      l[pivot]=lRes;
      // Recover coefficients directly from E(-1), E(0), E(1).
    const E=t=>edges.reduce((acc,[i,j])=>acc+(c[i]+t*l[i])*(c[j]+t*l[j]),0),low=E(-1),middle=E(0),high=E(1);
      const p=[middle,(high-low)/2,(high+low)/2-middle];
      ok(p.every(Number.isSafeInteger),"nonintegral polynomial coefficient");
      c[pivot]=0;
      l[pivot]=0;
      for(let k=0;k<formulas.length;k++){
        const x=max(interval[0],breaks[k]),y=min(interval[1],breaks[k+1]);
        if(compare(x,y)>0)continue;
        intersections++;
        const diff=p.map((z,h)=>z-formulas[k][h]),[a,b,g]=diff;
        ok(evalPoly(diff,x)>=0&&evalPoly(diff,y)>=0,"lower envelope missed endpoint");
        if(g>0){
          const crit=q(-b,0,2*g);
          if(compare(crit,x)>0&&compare(crit,y)<0){
            interior++;
            ok(evalPoly(diff,crit)>=0,"lower envelope missed interior stationary point")
          }
        }
        if(a===0&&b===0&&g===0)identical[k].push([x,y,pivot,mask]);
      }
    }
  }
  // An entire interval may be attained by the union of several exact policy domains.
  const covers=identical.map((segments,i)=>{
    segments.sort((a,b)=>compare(a[0],b[0])||-compare(a[1],b[1]));
    let z=breaks[i],witnesses=[];
    for(const [x,y,p,m] of segments){
      ok(compare(x,z)<=0,"claimed minimum breaks an attaining union");
      if(compare(y,z)>0){
        z=y;
        witnesses.push([m,p])
      }
    }
    ok(compare(z,breaks[i+1])===0,"no original attaining policies");
    return witnesses
  });
  ok(enumerated===13*4096&&edges.length===28,"original policy space");
  for(let k=1;k<formulas.length;k++)ok(evalPoly(formulas[k-1].map((x,j)=>x-formulas[k][j]),breaks[k])===0,"discontinuous adjacent envelopes");
  if(which==="max"){
    ok(evalPoly([-4,40,16],theta)===0&&compare(zero,theta)<0&&compare(theta,breaks[2])<0,"boundary root");
    for(let k=1;k<formulas.length;k++){
      const [,b,a]=formulas[k];
      ok(evalPoly([b,2*a,0],breaks[k])<0&&evalPoly([b,2*a,0],breaks[k+1])<0,"strict descent after final maximizer")
    }
  }
  return {which,enumerated,feasible,intersections,interiorQuadraticMinima:interior,certifiedByUnion:identical.map(s=>s.length),oneAttainingCoverPerPiece:covers,energyNumerators:formulas,denominator:which==="max"?1600:4900};
}

const read = (name) => readFileSync(new URL(name, import.meta.url), "utf8");
const sha256 = (s) => createHash("sha256").update(s).digest("hex");
const guard = read("../../c00-sharpness/C00PrimitiveGuard.lean");
const subdivision = read("subdivision.json");
if (sha256(guard) !== "680f3e5fcf2698f80a6c54912f2a59456f084c0c6ee78410326302b82b34324b" ||
    sha256(subdivision) !== "29c1802d37dce14741e3fffefb8d62a832fd74b65dbceda581fed6efa7e4b45c") {
  throw Error("Original graph or subdivision identity changed");
}
const cells = independentTetrahedron(guard, JSON.parse(subdivision));
const lines = ["max", "ascent"].map((name) => independentEnvelope(guard, name));
const result = {cells, lines};
const expected = JSON.parse(read("independent-replay.json"));
if (JSON.stringify(result) !== JSON.stringify(expected.result)) {
  throw Error("Independent verification differs from the recorded original result");
}
console.log(JSON.stringify(result, null, 2));
