// Exhaust all extensions of a published fourteen-point seven-distance core
// by one extra length which is the strict diameter of the enlarged configuration.
// Source: Alon Amit and Claude, planar-distance-sets v. g7-v1, commit
// f60293a1805d5574a842e128c09d9d1d884dc78c, seven-distances/fourteen/result.json.
// Usage: node fourteen-core-extensions.mjs path/to/fourteen/result.json
import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";

function checkLattices(sets){
  const Q=(x,y)=>x*x+x*y+y*y;
  const cross=(a,b,c)=>(b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0]);
  const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
  function rational(nums){for(const v of nums)if(!Number.isSafeInteger(v))throw Error("overflow");const g=nums.reduce(gcd);const f=nums.at(-1)<0?-g:g;return nums.map(v=>v/f);}
  const key=q=>rational(q).join("/");
  const dkey=(a,b)=>{const D=a[2]*b[2];return key([Q(a[0]*b[2]-b[0]*a[2],a[1]*b[2]-b[1]*a[2]),D*D]);};
  let minInterior=99,tested=0, validExtensions={}, worst=0; const bySize={};
  for(const set of sets){
    const P=set.points.map(v=>v.map(Number));
    const S=new Map(Object.entries(set.census).map(([k,v])=>[k+"/1",v]));
    if(S.size!==7||[set.A,set.B,set.C].join()!=="1,1,1/2"||P.flat().some(x=>!Number.isSafeInteger(x)))throw Error("unhandled input");
    const L=[...S.keys()].map(v=>+v.split('/')[0]),max=Math.max(...L);
    const n=P.length,boundary=new Set();
    for(let i=0;i<n;i++)for(let j=0;j<i;j++){
      const side=P.map(q=>cross(P[i],P[j],q));
      if(side.every(z=>z>=0)||side.every(z=>z<=0))side.forEach((z,k)=>{if(z===0)boundary.add(k)});
    }
    const interior=P.filter((_,i)=>!boundary.has(i));minInterior=Math.min(minInterior,interior.length);
    let T=null;
    for(const a of interior)for(const b of interior)for(const c of interior)if(!T&&cross(a,b,c))T=[a,b,c];
    if(!T)throw Error("no noncollinear interior anchors");
    const [a,b,c]=T;
    const coeff=p=>[2*(a[0]-p[0])+a[1]-p[1],a[0]-p[0]+2*(a[1]-p[1])];
    const [B,C]=coeff(b),[E,F]=coeff(c),det=B*F-C*E;
    const P0=P.map(([x,y])=>[x,y,1]);
    const actual=new Map();for(let i=0;i<n;i++)for(let j=0;j<i;j++){const z=dkey(P0[i],P0[j]);actual.set(z,(actual.get(z)??0)+1);}
    if(actual.size!==S.size||[...actual].some(([k,h])=>S.get(k)!==h))throw Error("supplied census mismatch");
    const extra=new Map();
    for(const i of L)for(const j of L)for(const k of L){
      const H=j-i-Q(...b)+Q(...a),I=k-i-Q(...c)+Q(...a);
      const X=rational([H*F-C*I,B*I-H*E,det]);
      if(dkey(X,[...a,1])!==i+"/1"||dkey(X,[...b,1])!==j+"/1"||dkey(X,[...c,1])!==k+"/1")continue;
      const edges=P0.map(p=>dkey(X,p));if(edges.includes("0/1"))continue;
      const more=[...new Set(edges.filter(z=>!S.has(z)))];if(more.length>1)continue;
      if(more.length){const [u,d]=more[0].split("/").map(Number);if(u<=max*d)continue;}
      extra.set(X.join(","),{X,edges});
    }
    const vertices=[...extra.values()];
    let feasible=0,bad=0;
    function extend(all,freq,newD,idx){
      if(n+all.length>=17 && newD){
        const total=n+all.length,rare=[...freq.values()].filter(x=>x<=total).length;
        const counts=bySize[total]??=( {extensions:0,minimumRare:99} );
        counts.extensions++;counts.minimumRare=Math.min(counts.minimumRare,rare);
        if(total===17)feasible++;
        if(rare<2)bad++;
      }
      for(let t=idx;t<vertices.length;t++){
        const v=vertices[t],edges=[...v.edges,...all.map(w=>dkey(v.X,w.X))],next=new Map(freq);
        let D=newD,ok=true;
        for(const z of edges){
          if(!S.has(z)){
            const [u,d]=z.split("/").map(Number);if(u<=max*d||(D&&z!==D)){ok=false;break;}D=z;
          }
          next.set(z,(next.get(z)??0)+1);
        }
        if(ok)extend([...all,v],next,D,t+1);
      }
    }
    extend([],S,null,0);worst+=bad;
    validExtensions[feasible]=(validExtensions[feasible]??0)+1;
    tested+=vertices.length;
  }
  return {catalogue:sets.length,minimumInteriorVertices:minInterior,admissibleSingleExtensions:tested,feasibleByShape:validExtensions,oneRare:worst,bySize};
}

function polygonExtensions(m,drop,center){
  const modulus={13:[1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1],14:[1,0,-1,0,1,0,-1,0,1,0,-1,0,1],15:[1,1,0,-1,-1,-1,0,1,1]}[m].map(BigInt);
  const deg=modulus.length-1,zero=Array(deg).fill(0n),one=zero.with(0,1n);
  const add=(a,b)=>a.map((x,i)=>x+b[i]),sub=(a,b)=>a.map((x,i)=>x-b[i]);
  const eq=(a,b)=>a.every((v,i)=>v===b[i]);
  function mul(a,b){const r=Array(2*deg-1).fill(0n);
    for(let i=0;i<deg;i++)for(let j=0;j<deg;j++)r[i+j]+=a[i]*b[j];
    for(let i=2*deg-2;i>=deg;i--)for(let j=0;j<deg;j++)r[i-deg+j]-=r[i]*modulus[j];
    return r.slice(0,deg);}
  const powers=[one],z=zero.with(1,1n);for(let j=1;j<=2*m;j++)powers.push(mul(z,powers.at(-1)));
  if(!eq(powers[2*m],one)||!eq(powers[m],one.map(x=>-x)))throw Error("cyclotomic root");
  const zz=k=>powers[(k%(2*m)+2*m)%(2*m)];
  function conjugate(a){const r=[...zero];for(let i=0;i<deg;i++){const b=zz(-i);for(let j=0;j<deg;j++)r[j]+=a[i]*b[j];}return r;}
  const fractionEq=(a,b)=>eq(mul(a[0],b[1]),mul(b[0],a[1]));
  function distance(a,b){
    const den=mul(a[1],b[1]),diff=sub(mul(a[0],b[1]),mul(b[0],a[1]));
    return [mul(diff,conjugate(diff)),mul(den,den)];}
  const P=[];
  for(let i=0;i<m;i++)if(i!==drop)P.push([zz(2*i),one]);
  if(center)P.push([zero,one]);
  const lengths=[],freq=[];
  function id(v){const i=lengths.findIndex(w=>fractionEq(w,v));
    if(i>=0)return i;lengths.push(v);return lengths.length-1;}
  for(let i=0;i<P.length;i++)for(let j=0;j<i;j++){
    const k=id(distance(P[i],P[j]));freq[k]=(freq[k]??0)+1;
  }
  if(lengths.length!==7)throw Error("expected seven radii");
  const old=lengths.map(v=>v[0]);const cand=[];
  function insert(X){
    if(P.some(p=>fractionEq(p,X))||cand.some(c=>fractionEq(c.X,X)))return;
    const ds=[],store=[];
    for(const p of P){
      const d=distance(p,X),i=old.findIndex(w=>eq(d[0],mul(w,d[1])));
      if(i<0){if(store.length&&!fractionEq(store[0],d))return;store.push(d);}
      ds.push(d);
    }
    cand.push({X,edges:ds.map(id)});
  }
  insert([zero,one]);
  for(let k=0;k<m;k++){
    const projections=[];
    for(let i=0;i<m;i++)if(i!==drop){const c=add(zz(2*i-k),zz(k-2*i));
      if(!projections.some(v=>eq(v,c)))projections.push(c);}
    if(projections.length<3)throw Error("degenerate axis");
    // Three distinct projected values produce distinct squared distances for
    // any noncentral point. At most one of them can be outside the base palette.
    for(let i=0;i<3;i++)for(let j=0;j<i;j++)for(const a of old)for(const b of old){
      if(eq(a,b))continue;const num=sub(b,a),den=sub(projections[i],projections[j]);
      insert([mul(zz(k),num),den]);
    }
  }
  const pairs=cand.map((c,i)=>cand.slice(0,i).map(v=>id(distance(c.X,v.X))));
  const tri=[];let feasible=0,minRare=null;
  function extend(selected,counts,newId,start){
    if(selected.length===17-P.length){
      if(newId<0)return;
      feasible++;
      const rare=counts.filter(h=>h>0&&h<=17).length;
      if(minRare===null||rare<minRare)minRare=rare;
      if(rare<2)tri.push(selected);return;
    }
    for(let i=start;i<cand.length;i++){
      const edges=[...cand[i].edges,...selected.map(j=>pairs[i][j])],f=[...counts];let D=newId,ok=true;
      for(const d of edges){if(d>=7){if(D>=0&&D!==d){ok=false;break;}D=d;}f[d]=(f[d]??0)+1;}
      if(ok)extend([...selected,i],f,D,i+1);
    }
  }
  extend([],freq,-1,0);
  return {m,drop,center,baseSpectrum:freq,admissiblePoints:cand.length,seventeenPointExtensions:feasible,minimumRare:minRare,offenders:tri};
}

const raw=readFileSync(process.argv[2]);
assert.equal(createHash('sha1').update('blob '+raw.length+'\0').update(raw).digest('hex'),'65aac456b0a7f6bbbf5215cdbab2ad6089376c39');
const census=JSON.parse(raw);
assert.deepEqual(census.plus,["the regular 13-gon with its centre","the regular 14-gon","the regular 15-gon minus a vertex"]);
const lattice=checkLattices(census.sets);
assert.deepEqual(lattice.bySize,{17:{extensions:860,minimumRare:4},18:{extensions:410,minimumRare:4},19:{extensions:78,minimumRare:4}});
assert.equal(lattice.oneRare,0);
const circular=[[13,-1,true],[14,-1,false],[15,0,false]].map(a=>polygonExtensions(...a));
assert.deepEqual(circular.map(x=>x.admissiblePoints),[0,1,2]);
console.log(JSON.stringify({source:"f60293a1805d5574a842e128c09d9d1d884dc78c",lattice,circular},null,2));
