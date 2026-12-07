'use strict';
const assert=require('node:assert/strict');
const {models,range,choose}=require('./pasch-cone-fillings.cjs');
const perm3=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const key=l=>l.slice().sort((a,b)=>a-b).join(',');
function marked(m) {
  const out=new Map();
  for(const l of m.lines)for(const perm of perm3){
    const L=perm.map(i=>l[i]), off=range(13).filter(x=>!L.includes(x));
    const enc=off.map(v=>{
      const pts=[...L,v];for(const y of pts)for(const x of pts.slice(0,pts.indexOf(y))){
        const z=m.op[x][y];if(!pts.includes(z))pts.push(z);
      }
      return m.lines.map(t=>t.map(x=>pts.indexOf(x)).sort((a,b)=>a-b)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
    }).sort((a,b)=>JSON.stringify(a).localeCompare(JSON.stringify(b)))[0];
    out.set(JSON.stringify(enc),enc);
  }return [...out.values()];
}
function build(lines) {
  const op=range(13).map(()=>Array(13).fill(-1)), pairs=range(13).map(()=>Array(13).fill(-1));
  for(const [i,L] of lines.entries())for(const a of L)for(const b of L)if(a!==b){
    op[a][b]=L.find(x=>x!==a&&x!==b);pairs[a][b]=i;
  }
  const meet=lines.map((a,i)=>lines.map((b,j)=>i===j?-1:(a.find(p=>b.includes(p))??-1)));
  return {lines,op,pairs,meet};
}
const all=models.map(m=>marked(m).map(build)),E=range(10).map(y=>y+3);
assert.deepEqual(all.map(a=>a.length),[4,29]);
function mappings(A,B,k) {
  const totals={}, examples={}, zeroMaps=[];
  for(const S of choose(E,k)){
    const indices=S.slice().sort((a,b)=>
      S.filter(y=>y!==b&&A.op[b][y]<3).length-S.filter(y=>y!==a&&A.op[a][y]<3).length);
    const image=new Int8Array(13).fill(-1);image[0]=0;image[1]=1;image[2]=2;
    const used=new Uint8Array(13);used[0]=used[1]=used[2]=1;
    const compatible=(n)=>{
      if(n===k){
        const rows=new Map(),D=[0,1,2,...S];
        for(let i=0;i<D.length;i++)for(let j=0;j<i;j++){
          const a=D[i],b=D[j],l=A.pairs[a][b],v=B.pairs[image[a]][image[b]];
          if(rows.has(l)&&rows.get(l)!==v)return;
          rows.set(l,v);
        }
        const ll=[...rows];
        for(let i=0;i<ll.length;i++)for(let j=0;j<i;j++){
          const [p,pp]=ll[i],[q,qq]=ll[j],u=A.meet[p][q],v=B.meet[pp][qq];
          if(u!==-1&&v!==-1&&image[u]!==v)return;
        }
        const mit=A.lines.filter(l=>l.every(x=>x>=3&&image[x]>=0)).length;
        totals[mit]=(totals[mit]||0)+1;if(!mit)zeroMaps.push(Array.from(image));if(!examples[mit])examples[mit]=Array.from(image);
        return;
      }
      const x=indices[n];for(const y of E)if(!used[y]){
        let good=true;for(let j=0;j<n;j++){
          const u=indices[j],v=image[u],t=A.op[x][u],w=B.op[y][v];
          if(t<3||w<3){if(t!==w){good=false;break;}}
          else if(image[t]>=0&&image[t]!==w||used[w]&&image[t]!==w){good=false;break;}
        }
        if(good){used[y]=1;image[x]=y;compatible(n+1);used[y]=0;image[x]=-1;}
      }
    };compatible(0);
  }return {totals,examples,zeroMaps};
}
const capCaches=new WeakMap();
function capReplay(A,B,k) {
  const perms=(a)=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(l=>[x,...l])):[[]];
  function profile(m,S) {
    const D=[0,1,2,...S],pattern=[],outside=[];
    for(let i=0;i<D.length;i++)for(let j=0;j<i;j++){
      const w=m.op[D[i]][D[j]],idx=D.indexOf(w);
      pattern.push(idx);
      if(idx<0) outside.push(w);
    }
    return {pattern:pattern.join(','),outside};
  }
  const caps=m=>choose(E,k).filter(s=>m.lines.every(l=>!l.every(x=>s.includes(x))));
  let saved=capCaches.get(B); if(!saved){saved=new Map();capCaches.set(B,saved);}
  let index=saved.get(k);if(!index){index=new Map();
  for(const U of caps(B))for(const seq of perms(U)){
    const p=profile(B,seq);if(!index.has(p.pattern))index.set(p.pattern,[]);
    index.get(p.pattern).push(p.outside);
  }
  saved.set(k,index);}
  let accepted=0;
  for(const S of caps(A)){
    const p=profile(A,S);
    for(const q of index.get(p.pattern)||[]){
      const pairs=p.outside.map((x,i)=>13*x+q[i]);
      if(new Set(pairs).size===pairs.length)accepted++;
    }
  }
  return accepted;
}
if(require.main===module){
  const tables=all.flat(), names=['cyclic-cyclic','cyclic-noncyclic','noncyclic-noncyclic'];
  const hist=names.map(()=>({})), positivePairs=names.map(()=>0), cyclicFive=[];
  for(let i=0;i<tables.length;i++)for(let j=0;j<=i;j++){
    const group=i<4?0:j<4?1:2;
    const {totals}=mappings(tables[i],tables[j],6);
    const zero=capReplay(tables[i],tables[j],6);
    assert.equal(zero,totals[0]||0);
    if(zero)positivePairs[group]++;
    for(const [m,n] of Object.entries(totals))hist[group][m]=(hist[group][m]||0)+n;
    if(group===0){
      const five=mappings(tables[i],tables[j],5).totals;
      assert.equal(capReplay(tables[i],tables[j],5),five[0]||0);
      cyclicFive.push([i,j,five[0]||0]);
    }
  }
  assert.deepEqual(positivePairs,[0,0,29]);
  console.log(JSON.stringify({orderedLineTypes:all.map(x=>x.length),unorderedModelPairTypes:[10,116,435],
    pairsWithMitreFreeSix:positivePairs,numberOfSixPointMapsByRequiredMitres:hist,
    numberOfMitreFreeFivePointMapsForCyclicPairs:cyclicFive},null,2));
}
module.exports={all,mappings};
