'use strict';
const assert = require('node:assert/strict');
const range = n => Array.from({length:n}, (_,i)=>i);
const permutations = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const popcount = mask => { let n=0; while(mask) { mask &= mask-1; n++; } return n; };

function grids() {
  const fixed = [[9,10,11,12], ...range(3).map(i=>[9,3*i,3*i+1,3*i+2]),
    ...range(3).map(i=>[10,i,i+3,i+6])];
  const out=[];
  for(let code=0; code<3**6; code++) {
    const lines=fixed.map(L=>L.slice()); let digits=code;
    for(const perm of permutations) {
      const color=digits%3; digits=Math.floor(digits/3);
      if(color)lines.push([10+color,...perm.map((j,i)=>3*i+j)]);
    }
    if(lines.some((L,i)=>lines.slice(0,i).some(K=>L.filter(v=>K.includes(v)).length>1)))continue;
    const adj=Array(13).fill(0);
    for(let i=0;i<13;i++)for(let j=0;j<i;j++)
      if(!lines.some(L=>L.includes(i)&&L.includes(j))){
        adj[i]|=1<<j;adj[j]|=1<<i;
      }
    out.push({lines,adj});
  }
  assert.equal(out.length,151);
  return out;
}

// Unchosen uncovered edges become 2-secants. Chosen edge-disjoint triangles
// become 3-secants. The remaining slot costs only decrease when a triangle is used.
function permits(grid, limits) {
  const adj=grid.adj.slice(), cost=adj.map(w=>2*popcount(w)/3);
  const fits=v=>v.sort((a,b)=>a-b).every((x,i)=>x<=limits[i]);
  const toggle=(i,j)=>{adj[i]^=1<<j;adj[j]^=1<<i;};
  function search() {
    if(fits(cost.slice()))return true;
    if(!fits(cost.map((x,i)=>x-Math.floor(popcount(adj[i])/2))))return false;
    let best=null;
    for(let i=0;i<13;i++)for(let j=0;j<i;j++)if(adj[i]>>j&1) {
      const third=range(13).filter(k=>(adj[i]&adj[j])>>k&1);
      if(!best||third.length<best.third.length)best={i,j,third};
    }
    if(!best)return false;
    const {i,j,third}=best;toggle(i,j);
    for(const k of third){
      toggle(i,k);toggle(j,k);cost[i]--;cost[j]--;cost[k]--;
      if(search())return true;
      toggle(i,k);toggle(j,k);cost[i]++;cost[j]++;cost[k]++;
    }
    if(search())return true;
    toggle(i,j);return false;
  }
  return search();
}

function verifyCompletion(grid) {
  const deleted=[];
  for(let a=0;a<13;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++) {
    const line=[a,b,c,d];
    if(line.every(x=>line.every(y=>x===y||(grid.adj[x]>>y&1))))deleted.push(line);
  }
  assert.equal(deleted.length,3);
  const all=[...grid.lines,...deleted];
  for(let i=0;i<13;i++)for(let j=0;j<i;j++)
    assert.equal(all.filter(l=>l.includes(i)&&l.includes(j)).length,1);
  for(const L of deleted)
    assert.equal(L.filter(i=>deleted.filter(K=>K.includes(i)).length===1).length,2);
}

const all=grids(), result=[];
for(const k of [3,5,7,9,11])for(let e=0;e<=Math.min(k-1,(13-k)/2);e++) {
  const f=[(15-k)/2+e,k-1-e,(13-k)/2-e,e],limits=f.flatMap((n,i)=>Array(n).fill(i));
  const good=all.filter(g=>permits(g,limits));
  const minimum=Math.min(...good.map(g=>g.lines.length));
  for(const g of good) {
    const genuine=g.lines.length, regular=g.adj.filter(x=>x===0).length;
    if(genuine===12)assert.equal(regular,9);
    if(k===11&&genuine===9)assert.equal(regular,2);
    if(k===7&&genuine===10)verifyCompletion(g);
  }
  result.push({signClass:k,sixHexagonPartners:e,minimum,accepted:good.length});
}
console.log(JSON.stringify({grids:all.length,result},null,2));
