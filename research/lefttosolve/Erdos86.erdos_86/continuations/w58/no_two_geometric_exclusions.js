'use strict';

// A Q4 square is dual to the edge joining its two fixed signed coordinates.
// Signed coordinate 2*i+s means that coordinate i has value s. The smallest
// two vertices of each dual edge identify a square without an orientation.
function ensure(b, message) { if (!b) throw new Error(message); }
const axes = [0,1,2,3];
const sites = Array.from({length: 16}, (_,x) => x);
const signed = Array.from({length: 8}, (_,v) => v);
const part = v => v >> 1;
const has = (mask,i) => !!(mask & (1 << i));
const pop = x => { let n=0; while(x){x &= x-1; n++;} return n; };
const squares = [];
const slot = Array.from({length: 8}, () => Array(8).fill(-1));
for (const u of signed) for (const v of signed) if(u<v && part(u)!==part(v)){
  const free = axes.filter(j => j!==part(u) && j!==part(v));
  const corners = sites.filter(x => ((x>>part(u))&1)===(u&1) &&
    ((x>>part(v))&1)===(v&1));
  const axisMask = (1<<free[0]) | (1<<free[1]);
  slot[u][v]=slot[v][u]=squares.length;
  squares.push({u,v,free,axisMask,corners});
}
function incidence(mask){
  const b=Array(16).fill(0);
  for(let k=0;k<24;k++)if(has(mask,k))for(const x of squares[k].corners)b[x]++;
  return b;
}
// Every nonempty admissible family is one simple dual cycle of length 4..6,
// containing the marked edge and missing one entire coordinate part.
function candidates(start,next){
  const masks=new Set();
  for(const omitted of axes)if(omitted!==part(start)&&omitted!==part(next)){
    const vertices=signed.filter(v=>part(v)!==omitted);
    function extend(path,mask){
      const last=path[path.length-1];
      if(path.length>=4 && part(last)!==part(start)){
        const cycle=mask | (1<<slot[last][start]);
        if(Math.max(...incidence(cycle))<=2)masks.add(cycle);
      }
      for(const w of vertices)if(!path.includes(w)&&part(w)!==part(last))
        extend([...path,w],mask | (1<<slot[last][w]));
    }
    extend([start,next],1<<slot[start][next]);
  }
  return [...masks].sort((a,b)=>a-b);
}
// Independent generation: enumerate edge subsets of K_{2,2,2} containing
// the marked edge and retain exactly those with all degrees 0/2 and b<=2.
function candidatesBySubsets(start,next){
  const masks=new Set(),mark=slot[start][next];
  for(const omitted of axes)if(omitted!==part(start)&&omitted!==part(next)){
    const others=squares.map((_,k)=>k).filter(k=>k!==mark &&
      [squares[k].u,squares[k].v].every(v=>part(v)!==omitted));
    for(let bits=0;bits<(1<<others.length);bits++){
      let mask=1<<mark;
      const d=Array(8).fill(0); d[start]++;d[next]++;
      for(let j=0;j<others.length;j++)if(has(bits,j)){
        const k=others[j]; mask |= 1<<k;d[squares[k].u]++;d[squares[k].v]++;
      }
      if(d.every(t=>t===0||t===2)&&Math.max(...incidence(mask))<=2)masks.add(mask);
    }
  }
  return [...masks].sort((a,b)=>a-b);
}
function sideOptions(A,B){
  const allow=Array(8).fill(15);
  for(let k=0;k<24;k++)if(has(A|B,k)){
    const {u,v,axisMask}=squares[k];
    allow[u]&=axisMask;allow[v]&=axisMask;
  }
  return allow;
}
// A base edge x,x^i describes the only possible mixed empty square with
// that base edge and the fifth axis. Both its endpoints must have room,
// and its base direction must work in every occupied side facet.
function edgeAllowed(x,i,cap,allow){
  return cap[x]>0 && cap[x^(1<<i)]>0 &&
    axes.every(j=>j===i||has(allow[2*j+((x>>j)&1)],i));
}
function obstruction(A,B){
  const allow=sideOptions(A,B);
  if(allow.some(s=>s===0))return 'sideFacet';
  const a=incidence(A),b=incidence(B),cap=sites.map(x=>2-Math.max(a[x],b[x]));
  for(let k=0;k<24;k++)if(has(A^B,k)){
    const f=squares[k], possible=f.corners.some(x=>f.free.some(i=>
      !has(x,i) && edgeAllowed(x,i,cap,allow)));
    if(!possible)return 'oddPrism';
  }
  throw new Error('unexcluded pair '+A+','+B);
}
const lower=candidates(4,6),upper=candidates(0,2);
ensure(JSON.stringify(lower)===JSON.stringify(candidatesBySubsets(4,6)),'lower completeness');
ensure(JSON.stringify(upper)===JSON.stringify(candidatesBySubsets(0,2)),'upper completeness');
const counts={sideFacet:0,oddPrism:0};
for(const A of lower)for(const B of upper)counts[obstruction(A,B)]++;
const lens=xs=>Object.fromEntries([4,5,6].map(k=>[k,xs.filter(s=>pop(s)===k).length]));
ensure(lower.length===45&&upper.length===45,'facet counts');
ensure(counts.sideFacet===1924&&counts.oddPrism===101,'obstruction counts');
process.stdout.write(JSON.stringify({
  dimension:5,lowerPinnedAxes:[0,1],upperPinnedAxes:[2,3],separatingAxis:4,
  lowerCyclesByLength:lens(lower),upperCyclesByLength:lens(upper),
  familyPairs:lower.length*upper.length,counts,
  kernelChecked:false
},null,2)+'\n');
