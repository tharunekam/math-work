import fs from 'node:fs';
import path from 'node:path';
import {fileURLToPath} from 'node:url';
import {createHash} from 'node:crypto';
import {physicalAdj,exactPhysical,vHull} from './verify-pole-physical-skeleton.mjs';
import {poleOrderList} from './verify-pole-extreme-fibers.mjs';
import {adaptiveCatalog,physicalTable} from './verify-pole-296-pyramids.mjs';

const here=path.dirname(fileURLToPath(import.meta.url));
const read=name=>fs.readFileSync(path.join(here,name),'utf8');
const first=read('pole-296-pyramid-certificates.json');
if(createHash('sha256').update(first).digest('hex')!=='4a915d935ea4d0c350d2a927932c236df84dd610d68ed7fece913154cf1c5b34')throw Error('primary proof mismatch');
const primary=JSON.parse(first), extra=JSON.parse(read('pole-296-strict-additional-halves.json'));
if(!extra.complete||extra.cells.length!==62)throw Error('secondary proof count');
const add=new Map(extra.cells.map(q=>[q.faces.join(),q]));
const input=JSON.parse(read('pole-physical-skeleton-input.json')).find(q=>q.u===0);
const rows=exactPhysical(0,input),V=vHull(rows,{cap:60000}).V;
const adj=physicalAdj(),ord=poleOrderList(adj),opts=adaptiveCatalog(adj,ord);
for(let i=0;i<16;i++)for(let j=i+1;j<16;j++){
  if((adj[i]>>j&1)&&(adj[i]&adj[j]))throw Error('physical graph contains a triangle');
}
const all=V[0].map((_,i)=>V[0].map((_,j)=>+(i===j))).concat(rows);
const dot=(a,b)=>a.reduce((t,x,i)=>t+x*b[i],0);
const F=all.map(r=>new Set(V.map((w,i)=>dot(w,r)===0?i:-1).filter(i=>i>=0)));
const W=V.map(w=>w.reduce((a,b)=>a+b,0));
const edgePairs=adj.flatMap((m,i)=>adj.map((_,j)=>[i,j]).filter(([i,j])=>j>i&&(m>>j&1)));
const states=new Array(V.length);
function state(i) {
  if(!states[i]){
    const raw=physicalTable(V[i],adj,ord,opts).bytes;
    states[i]={raw,diagonal:new Int32Array(raw.length/16).fill(-1)};
  }
  return states[i];
}
function diagonalEnergy(i,k) {
  const s=state(i);if(k<0||k>=s.diagonal.length)throw Error('unknown half selector');
  if(s.diagonal[k]!==-1)return s.diagonal[k];
  let e=0,o=16*k,amount=0;
  for(let j=0;j<16;j++){const x=s.raw[o+j];if(x<0||x>2*V[i][j])throw Error('half capacity');amount+=x;}
  if(amount!==W[i])throw Error('half mass');
  for(const [a,b]of edgePairs)e+=2*s.raw[o+a]*s.raw[o+b];
  if(e>=2**31)throw Error('integer energy bound');s.diagonal[k]=e;return e;
}
function cross(i,j,k) {
  diagonalEnergy(i,k);diagonalEnergy(j,k);
  const x=state(i).raw,y=state(j).raw,off=16*k;let e=0;
  for(const [a,b]of edgePairs)e+=x[off+a]*y[off+b]+x[off+b]*y[off+a];
  return e;
}
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function rat(x,y){const a=BigInt(x),b=BigInt(y);if(b<=0n)throw Error('nonpositive denominator');const g=gcd(a,b);return [a/g,b/g];}
const less=(x,y)=>x[0]*y[1]<y[0]*x[1];
const min=(a,b)=>!a||less(b,a)?b:a;
const asText=q=>q[0].toString()+'/'+q[1].toString();
const plus=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]);
const times=(a,b)=>rat(a[0]*b[0],a[1]*b[1]);
const inv=a=>rat(a[1],a[0]);
const leq=(a,b)=>!less(b,a);
let universal=null,worst=null,secondCases=0,polarized=0,ownChecks=0,maxCount=0,maxW=0,minExtra=null;
let mixedChecks=0;
const perCell=[];
const allZero=new Set();let used=0;
for(const cell of primary.cells){
  if(!cell.controls.every(([i,c])=>Number.isInteger(i)&&Number.isSafeInteger(c)&&c>0))throw Error('primary weights');
  const ids=V.map((_,i)=>cell.faces.every(j=>F[j].has(i))?i:-1).filter(i=>i>=0);
  for(const i of cell.apices)if(!ids.includes(i))ids.push(i);
  const C=cell.controls.reduce((s,[,m])=>s+m,0);maxCount=Math.max(maxCount,C);
  const zeros=[],positive=[],positiveDiagonals=[];let b=null;
  for (const i of ids){
    if(100*C*W[i]*W[i]>=Number.MAX_SAFE_INTEGER)throw Error('primary arithmetic bound');
    let mix=0;for(const [k,m]of cell.controls)mix+=m*diagonalEnergy(i,k);
    const r=4*C*W[i]*W[i]-25*mix;
    if(r<0)throw Error('negative primary diagonal');
    if(!r){zeros.push(i);allZero.add(i);}else{const value=rat(r,200*C*W[i]*W[i]);b=min(b,value);positive.push(i);positiveDiagonals.push(value);}
    ownChecks++;maxW=Math.max(maxW,W[i]);
  }
  if(!b)throw Error('empty strict primary complement');
  const pos=ids.length-zeros.length;
  // Every normalized capacity in this cell has a representation using at most 16 of its generators.
  positiveDiagonals.sort((a,b)=>less(a,b)?-1:less(b,a)?1:0);
  b=inv(positiveDiagonals.slice(0,16).map(inv).reduce(plus,[0n,1n]));
  let checkedSplit=null,checkedMixed=null;
  const sec=add.get(cell.faces.join());let gap=b;
  if(zeros.length){
    used++;
    if(!sec||sec.zero_rays.join()!==zeros.join())throw Error('incorrect secondary support');
    if(!sec.controls.length||sec.controls.some(([k,m])=>!Number.isInteger(k)||!Number.isSafeInteger(m)||m<=0))throw Error('secondary weights');
    const c=sec.controls.reduce((s,[,m])=>s+m,0);
    let h=null;
    for(let a=0;a<zeros.length;a++)for(let b=0;b<=a;b++){
      const i=zeros[a],j=zeros[b];if(100*c*W[i]*W[j]>=Number.MAX_SAFE_INTEGER)throw Error('secondary arithmetic bound');
      const r=4*c*W[i]*W[j]-25*sec.controls.reduce((tot,[k,m])=>tot+m*cross(i,j,k),0);
      if(r<=0)throw Error('missing secondary strictness');
      polarized++;h=min(h,rat(r,c*W[i]*W[j]));
    }
    const target=rat(...sec.residual_normalized);
    if(asText(h)!==asText(target))throw Error('secondary minimum');
    minExtra=min(minExtra,h);h=rat(h[0],200n*h[1]);
    // The secondary coefficient on each marked-to-positive pair is a true cross energy.
    // Every marked generator supplies a linear cost for a proposed unmarked half.
    const prices=zeros.map(i=>Array.from({length:16},(_,v)=>sec.controls.reduce((a,[k,m])=>{
      let sum=0;for(let u=0;u<16;u++)if(adj[v]>>u&1)sum+=state(i).raw[16*k+u];
      return a+m*sum;
    },0)));
    const common=zeros.reduce((a,i)=>a*BigInt(W[i])/gcd(a,BigInt(W[i])),1n);
    const normalized=prices.map((price,r)=>price.map(x=>BigInt(x)*(common/BigInt(W[zeros[r]]))));
    const orders=new Map();
    for(let mask=1;mask<2**zeros.length;mask++){
      const scores=Array.from({length:16},(_,k)=>normalized.reduce((a,v,r)=>a+((mask>>r&1)?v[k]:0n),0n));
      for(const dir of [1,-1]){
        const order=Array.from({length:16},(_,i)=>i).sort((u,v)=>scores[u]<scores[v]?-1:scores[u]>scores[v]?1:dir*(u-v));
        orders.set(order.join(),order);
      }
    }
    let mixed=null;
    for(const j of positive){
      function worstPair(energy){
        let num=0,den=1;
        for(let r=0;r<zeros.length;r++){
          const mass=W[zeros[r]],n=energy(r);
          if(!Number.isSafeInteger(n*den)||!Number.isSafeInteger(num*mass))throw Error('cross rational range');
          if(n*den>num*mass){num=n;den=mass;}
        }
        return [num,den];
      }
      let [num,den]=worstPair(r=>sec.controls.reduce((s,[k,m])=>s+m*cross(zeros[r],j,k),0));
      for(const order of orders.values()){
        const half=new Array(16).fill(0);let remaining=W[j];
        for(const v of order){half[v]=Math.min(2*V[j][v],remaining);remaining-=half[v];}
        if(remaining||half.some((v,r)=>v<0||v>2*V[j][r]))throw Error('single physical extension');
        const [n,d]=worstPair(r=>dot(prices[r],half));
        if(n*den<num*d){num=n;den=d;}
      }
      if(100*c*W[j]*den>=Number.MAX_SAFE_INTEGER||!Number.isSafeInteger(25*num))throw Error('secondary bound');
      mixed=min(mixed,rat(4*c*W[j]*den-25*num,200*c*W[j]*den));mixedChecks+=zeros.length;
    }
    // For any physical half of mass 1/2 in this triangle-free graph, unordered cost is at most 1/16.
    const z=[-17n,400n],grid=65536;
    function splitWorks(j){const t=rat(j,grid),u=rat(grid-j,grid),q=times(t,t),ut=times(u,t),goal=times(b,q);
      const mid=plus(times(h,u),times(mixed,t));
      const end=plus(plus(times(h,times(u,u)),times([2n,1n],times(mixed,ut))),times(z,q));
      return leq(goal,h)&&leq(goal,mid)&&leq(goal,end);
    }
    let lo=0,hi=grid+1;while(lo+1<hi){const j=Math.floor((lo+hi)/2);if(splitWorks(j))lo=j;else hi=j;}
    if(!lo||!splitWorks(lo))throw Error('no verified positive subdivision');
    const t=rat(lo,grid);gap=times(b,times(t,t));checkedSplit=asText(t);checkedMixed=asText(mixed);
    secondCases++;
  }else if(sec)throw Error('spurious secondary case');
  perCell.push({faces:cell.faces,gap:asText(gap),primary_harmonic:asText(b),secondary_split:checkedSplit,least_secondary_mixed:checkedMixed});
  if(!universal||less(gap,universal)){universal=gap;worst=cell.faces;}
}
if(used!==add.size||primary.cells.length!==379||V.length!==5237||secondCases!==62)throw Error('support coverage');
const inverseCeiling=(universal[1]+universal[0]-1n)/universal[0];
const old=rat(23882866335n,20933573915604680704n);if(!less(old,universal))throw Error('original strictness not improved');
console.log(JSON.stringify({representative:296,source_rays:V.length,full_dimensional_cells:primary.cells.length,primary_diagonal_checks:ownChecks,secondary_hulls:secondCases,secondary_hull_pairs:polarized,secondary_cross_pairs:mixedChecks,normalized_gap:asText(universal),simple_reciprocal_bound:asText(rat(1n,inverseCeiling)),limiting_facet_path:worst,per_cell:perCell},null,2));
