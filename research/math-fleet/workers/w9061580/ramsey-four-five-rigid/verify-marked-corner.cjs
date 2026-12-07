'use strict';
const {inputs,count,vertices,variance}=require('./verify-minimum-deficit.cjs');
function cornerIndex(graphs) {
  const output=new Map;
  function perm(xs) {
    return xs.length?xs.flatMap((x,i)=>perm(xs.filter((_,j)=>j!==i)).map(p=>[x,...p])):[[]];
  }
  for(const g of graphs) for(let v=0;v<10;v++) for(const u of vertices(g[v])) {
    const I=vertices(g[v]&~(1<<u)),J=vertices(g[u]&~(1<<v)),H=vertices(1023&~(g[v]|g[u]));
    if(I.length!==3 || (J.length!==2&&J.length!==3))continue;
    for(const is of perm(I)) for(const js of perm(J)) for(const hs of perm(H)) {
      let fixed=0,offset=0;
      for(let i=1;i<hs.length;i++)for(let j=0;j<i;j++)fixed|=((g[hs[i]]>>hs[j])&1)<<offset++;
      for(const list of [is,js])for(const x of list)for(const w of hs)fixed|=((g[x]>>w)&1)<<offset++;
      let pattern=0;
      for(let i=0;i<is.length;i++)for(let j=0;j<js.length;j++)pattern|=((g[is[i]]>>js[j])&1)<<(i*js.length+j);
      const key=J.length+':'+fixed;
      if(!output.has(key))output.set(key,new Set);
      output.get(key).add(pattern);
    }
  }
  return output;
}
function cornerLookup(P,F,index) {
  const {A,B}=P,{u,z,S,W,xz,rowW}=F,I=vertices(A[z]&~(1<<u)),J=vertices(xz&S),H=vertices(xz&W);
  if(I.length!==3 || (J.length!==2&&J.length!==3))return null;
  let key=0,offset=0;
  for(let i=1;i<H.length;i++)for(let j=0;j<i;j++)key|=((B[H[i]]>>H[j])&1)<<offset++;
  for(const x of I)for(const w of H)key|=((rowW[x]>>w)&1)<<offset++;
  for(const x of J)for(const w of H)key|=((B[x]>>w)&1)<<offset++;
  return index.get(J.length+':'+key)||false;
}
function cornerPropagate(P,F,rows,cols,index,visit) {
  const choices=cornerLookup(P,F,index);
  if(choices===false)return 0;
  if(choices===null){visit(rows,cols);return 1}
  const I=vertices(P.A[F.z]&~(1<<F.u)),J=vertices(F.xz&F.S);
  function classify(opts,sites) {
    const parts=Array.from({length:1<<sites.length},()=>[]);
    for(const x of opts){
      let word=0;
      for(let i=0;i<sites.length;i++)word|=((x>>sites[i])&1)<<i;
      parts[word].push(x);
    }
    return parts;
  }
  const rowGroups=I.map(x=>classify(rows[x],J)),columnGroups=J.map(x=>classify(cols[x],I));
  let retained=0;
  for(const pattern of choices) {
    const nextRows=rows.slice(),nextCols=cols.slice();
    let good=true;
    for(let i=0;i<I.length;i++){
      nextRows[I[i]]=rowGroups[i][(pattern>>(i*J.length))&((1<<J.length)-1)];
      if(!nextRows[I[i]].length){good=false;break}
    }
    if(!good)continue;
    for(let j=0;j<J.length;j++){
      let mask=0;for(let i=0;i<I.length;i++)mask|=((pattern>>(i*J.length+j))&1)<<i;
      nextCols[J[j]]=columnGroups[j][mask];
      if(!nextCols[J[j]].length){good=false;break}
    }
    if(good){retained++;visit(nextRows,nextCols)}
  }
  return retained;
}
if(require.main===module){
  const [A]=inputs(),full=cornerIndex(A),high=cornerIndex(A.filter(g=>variance(g)>=6));
  function stats(ix){return [ix.size,[...ix.values()].reduce((s,x)=>s+x.size,0)]}
  const results=[stats(full),stats(high)];
  if(JSON.stringify(results)!==JSON.stringify([[8784,29376],[6102,14256]]))throw Error('Unexpected corner counts');
  console.log(JSON.stringify(results));
}
module.exports={cornerIndex,cornerLookup,cornerPropagate};
