import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

const range = n => Array.from({length:n},(_,i)=>i);
const sum = v => v.reduce((s,x)=>s+x,0n);
const dot = (a,b) => sum(a.map((v,i)=>v*b[i]));
const gcd = (a,b) => b===0n ? (a<0n?-a:a) : gcd(b,a%b);
const units = range(11).map(i=>range(11).map(j=>BigInt(i===j)));
const pairs = [[0,1],[1,2],[0,2]];
export function geometry(which,denominator=60,index=0) {
  const [p,q] = pairs[which];
  const group = [0,1,2,p,q];
  const sites = range(13);
  function adjacent(i,j) {
    if (j<i) return adjacent(j,i);
    if (i===j) return false;
    if (j<5) return group[i]!==group[j] && !(i===3 && j===4);
    if (i<5) return j<11 && (j-5)%3===group[i];
    if (j<11) return j-i===1 || j-i===5;
    if (i<11) return (i-5)%2===j-11;
    return true;
  }
  const adj=sites.map(i=>sites.map(j=>Number(adjacent(i,j))));
  const masks=adj.map(row=>row.reduce((m,b,k)=>m+(b<<k),0));
  const independent=m=>sites.every(i=>!(m>>i&1)||!(m&masks[i]));
  const maximal=range(1<<13).filter(m=>independent(m)&&sites.every(i=>(m>>i&1)||(m&masks[i])));
  const physical=x=>[...group.map(g=>x[g]*BigInt(g===p||g===q?1:2)),...x.slice(3).map(v=>2n*v)];
  const rows=[];
  for(const i of range(7).map(i=>i+5)) rows.push(units.map(x=>3n*dot(physical(x),adj[i].map(BigInt))-2n));
  rows.push(units.map(x=>sum(x)-BigInt(denominator)*(x[9]+x[10])));
  rows.push(units.map(x=>x[0]-x[1]),units.map(x=>x[1]-x[2]));
  if(index>0) for(const g of range(3))rows.push(units.map(x=>x[g]-BigInt(index-(g===2?2:1))*(x[9]+x[10])));
  for(const m of maximal)rows.push(units.map(x=>4n-5n*sum(physical(x).filter((v,j)=>m>>j&1))));
  return {rows,physical,adj,masks,independent};
}

// In a pointed polyhedral cone two distinct extreme rays span an edge of its
// normalized section precisely when no third extreme ray lies on all their
// common tight rows. This incidence test also works on lower-dimensional faces.
export function extremeRays(rows) {
  let rays=units.map((x,i)=>({x,tight:2047n^(1n<<BigInt(i))}));
  for(const [k,row] of rows.entries()) {
    const bit=1n<<BigInt(k+11), value=rays.map(r=>dot(r.x,row));
    const old=rays,positive=[],negative=[];
    rays=[];
    for(const [i,r] of old.entries()) {
      if(value[i]>=0n) rays.push({x:r.x,tight:r.tight|(value[i]===0n?bit:0n)});
      if(value[i]>0n) positive.push(i);
      if(value[i]<0n) negative.push(i);
    }
    for(const i of positive)for(const j of negative) {
      const face=old[i].tight&old[j].tight;
      if(old.some((r,k)=>k!==i&&k!==j&&(r.tight&face)===face))continue;
      const x=old[i].x.map((v,k)=>value[i]*old[j].x[k]-value[j]*v);
      const d=x.reduce(gcd,0n); rays.push({x:x.map(v=>v/d),tight:face|bit});
    }
  }
  assert.equal(new Set(rays.map(r=>r.x.join(','))).size,rays.length);
  for(const {x} of rays){assert(x.every(t=>t>=0n));assert(rows.every(row=>dot(x,row)>=0n));}
  return rays.map(r=>r.x);
}

function half(v,t,G) {
  assert(G.independent(t.I)&&G.independent(t.J)&&!(t.I&t.J));
  assert(Number.isInteger(t.style)&&t.style>=0&&t.style<=5);
  const idx=range(13),adj=G.adj.map(r=>r.map(BigInt)),S=sum(v);
  const y=idx.map(i=>t.I>>i&1?2n*v[i]:0n);
  const cost=j=>sum(idx.map(i=>(t.I>>i&1)?v[i]*adj[j][i]:0n));
  const rank=j=>{
    const c=cost(j),d=dot(v,adj[j]),k=BigInt(j);
    return [[c,k],[c,-k],[c,d,k],[c,-d,-k],[4n*c-d,c,k],[4n*c+d,c,-k]][t.style];
  };
  const cmp=(a,b)=>a<b?-1:a>b?1:0;
  const order=idx.filter(j=>t.J>>j&1).sort((i,j)=>{
    const a=rank(i),b=rank(j);for(const k of range(a.length))if(a[k]!==b[k])return cmp(a[k],b[k]);return i-j;
  });
  let remaining=S-sum(y); assert(remaining>=0n);
  function take(i){const free=2n*v[i]-y[i];const a=remaining<free?remaining:free;y[i]+=a;remaining-=a;}
  for(const j of order)take(j);
  while(remaining>0n){
    const available=idx.filter(j=>y[j]<2n*v[j]);
    available.sort((i,j)=>cmp(dot(y,adj[i]),dot(y,adj[j]))||(t.style%2?j-i:i-j));
    take(available[0]);
  }
  assert.equal(sum(y),S);assert(idx.every(i=>y[i]>=0n&&y[i]<=2n*v[i]));return y;
}
export function verify(which,proof,denominator=60,index=0) {
  const G=geometry(which,denominator,index),V=extremeRays(G.rows).map(G.physical),S=V.map(sum);
  assert.equal(V.length,proof.n);assert(V.length>0);
  const adj=G.adj.map(r=>r.map(BigInt));
  const policies=proof.terms.map(t=>{assert.equal(t.kind,'greedy-pair');const w=BigInt(t.weight);assert(w>0n);
    const Y=V.map(v=>half(v,t,G));const D=Y.map(y=>adj.map(row=>dot(row,y)));return {w,Y,D};});
  const W=sum(policies.map(t=>t.w));assert(W>0n);let controls=0,tight=0;
  for(const i of range(V.length))for(const j of range(i+1)){
    const z=sum(policies.map(t=>t.w*dot(t.Y[i],t.D[j]))),gap=4n*W*S[i]*S[j]-25n*z;
    assert(gap>=0n); if(!gap)tight++;controls++;
  }
  return {pair:pairs[which],rays:V.length,terms:policies.length,controls,tight};
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const filename=process.argv.includes('--index-five')?'five-index-policies.json':'ordered-degree-policies.json';
  const packet=JSON.parse(readFileSync(new URL(filename,import.meta.url)));
  console.log(JSON.stringify(packet.cases.map((c,k)=>verify(k,c,packet.denominator,packet.index||0)),null,2));
}

