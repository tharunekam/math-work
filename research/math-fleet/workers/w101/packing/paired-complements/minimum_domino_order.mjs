import fs from "node:fs";
import {fileURLToPath} from "node:url";

// Enumerate all ordered horizontal-level graphs with n tile edges. Every
// internal level in a tiling receives and emits at least one tile. Parallel
// tiles between the same two levels must have different orientations, since
// otherwise their short sides coincide. Three such tiles are impossible.
export function enumerateLevelGraphs(n,onGraph) {
  if(!Number.isInteger(n)||n<1||n>12)throw Error("unsupported order");
  const stats=[];
  for(let levels=2;levels<=n+1;levels++){
    const incoming=new Int16Array(levels),edges=[];
    let count=0;
    function floor(bottom,left){
      if(bottom===levels-1){
        if(left===0 && incoming[bottom]){count++;onGraph(levels,edges);}
        return;
      }
      if(bottom>0 && !incoming[bottom])return;
      const future=levels-bottom-2;
      let vacant=0;
      for(let j=bottom+1;j<levels;j++)if(!incoming[j])vacant++;
      if(left<future+1||left<vacant)return;
      function row(target,spent) {
        if(target===levels){
          if(spent)floor(bottom+1,left-spent);
          return;
        }
        row(target+1,spent);
        const max=Math.min(2,left-future-spent);
        for(let k=1;k<=max;k++){
          edges.push([bottom,target]);incoming[target]++;
          row(target+1,spent+k);
        }
        for(let k=1;k<=max;k++){edges.pop();incoming[target]--;}
      }
      row(bottom+1,0);
    }
    floor(0,n);stats.push([levels,count]);
  }
  return stats;
}

export function squareNetworkCandidates(levels,edges) {
  const n=edges.length,top=levels-1;
  function determinant(matrix) {
    if(!matrix.length)return 1n;
    const a=matrix.map(row=>row.slice());
    let previous=1n,sign=1n;
    for(let j=0;j<a.length-1;j++){
      if(!a[j][j]){
        const p=a.findIndex((r,i)=>i>j&&r[j]!==0n);
        if(p<0)return 0n;
        [a[j],a[p]]=[a[p],a[j]];sign=-sign;
      }
      const pivot=a[j][j];
      for(let i=j+1;i<a.length;i++)for(let k=j+1;k<a.length;k++){
        const z=a[i][k]*pivot-a[i][j]*a[j][k];
        if(z%previous)throw Error("nonintegral Bareiss step");
        a[i][k]=z/previous;
      }
      previous=pivot;
    }
    return sign*a.at(-1).at(-1);
  }
  const mat=Array.from({length:top},()=>Array(top).fill(0n));
  const c=Array(n).fill(1);
  function add(i,weight) {
    const [u,v]=edges[i];
    if(u)mat[u-1][u-1]+=weight;
    mat[v-1][v-1]+=weight;
    if(u){mat[u-1][v-1]-=weight;mat[v-1][u-1]-=weight;}
  }
  for(let i=0;i<n;i++)add(i,1n);
  mat[top-1][top-1]-=2n;
  const stats={patterns:0,modular_prune:false,square:0,strict_levels:0,distinct:0};
  const candidates=[];
  if(determinant(mat)%3n!==0n){stats.modular_prune=true;return {stats,candidates};}
  function solve(){
    stats.patterns++;
    if(determinant(mat)!==0n)return;
    stats.square++;
    const sub=mat.slice(0,-1).map(row=>row.slice(0,-1)),den=determinant(sub);
    if(den<=0n)throw Error("nonpositive Dirichlet determinant");
    const rhs=mat.slice(0,-1).map(r=>-r.at(-1));
    const y=[0n];
    for(let j=0;j<sub.length;j++){
      const m=sub.map((row,i)=>row.map((v,k)=>k===j?rhs[i]:v));
      y.push(determinant(m));
    }
    y.push(den);
    if(y.some((v,j)=>j&&v<=y[j-1]))return;
    stats.strict_levels++;
    const strips=edges.map(([u,v],i)=>{
      const h=y[v]-y[u],w=BigInt(c[i])*h;
      return [w<2n*h?w:2n*h,2n*y[u],w,2n*h];
    });
    if(new Set(strips.map(t=>t[0].toString())).size!==n)return;
    stats.distinct++;
    function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
    const divisor=strips.flat().reduce(gcd,2n*den);
    function exact(v){
      const z=v/divisor;
      if(v%divisor||z>BigInt(Number.MAX_SAFE_INTEGER))throw Error("nonintegral or unsafe output");
      return Number(z);
    }
    candidates.push({side:exact(2n*den),strips:strips.map(t=>t.map(exact)),
      levels:y.map(p=>exact(2n*p)),conductances:c.slice()});
  }
  const incoming=Array.from({length:levels},()=>[]),outgoing=Array.from({length:levels},()=>[]);
  for(let i=0;i<n;i++){const [u,v]=edges[i];outgoing[u].push(i);incoming[v].push(i);}
  const adjacent=Array.from({length:n},()=>[]), fixed=new Int8Array(n).fill(-1);
  function different(a,b){adjacent[a].push(b);adjacent[b].push(a);}
  for(let i=0;i+1<n;i++)if(edges[i][0]===edges[i+1][0]&&edges[i][1]===edges[i+1][1]){
    different(i,i+1);fixed[i]=0;fixed[i+1]=1;
  }
  for(let v=1;v<top;v++)if(incoming[v].length===1&&outgoing[v].length===1){
    different(incoming[v][0],outgoing[v][0]);
  }
  if(outgoing[0].length===1 && incoming[top].length===1 && outgoing[0][0]!==incoming[top][0]){
    different(outgoing[0][0],incoming[top][0]);
  }
  const lowerDet=determinant(mat), innerDet=determinant(mat.slice(0,-1).map(row=>row.slice(0,-1)));
  if(lowerDet>0n || 4n*lowerDet+6n*innerDet<0n){stats.range_prune=true;return {stats,candidates};}
  const parity=new Int8Array(n).fill(-1),groups=[];
  for(let root=0;root<n;root++){
    if(parity[root]!==-1)continue;
    const members=[root];parity[root]=0;let seed=-1;
    for(let k=0;k<members.length;k++){
      const v=members[k];
      if(fixed[v]!==-1){const want=fixed[v]^parity[v];if(seed>=0&&seed!==want)return {stats,candidates};seed=want;}
      for(const u of adjacent[v]){
        if(parity[u]===-1){parity[u]=parity[v]^1;members.push(u);}
        else if(parity[u]===parity[v])return {stats,candidates};
      }
    }
    groups.push({members,choices:seed===-1?[0,1]:[seed]});
  }
  function choose(g){
    if(g===groups.length){solve();return;}
    const {members,choices}=groups[g];
    for(const seed of choices){
      for(const e of members)if(seed^parity[e]){c[e]=4;add(e,3n);}
      choose(g+1);
      for(const e of members)if(seed^parity[e]){c[e]=1;add(e,-3n);}
    }
  }
  choose(0);
  return {stats,candidates};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const [countText,out]=process.argv.slice(2),count=Number(countText);
  if(!out)throw Error("Usage: node minimum_domino_order.mjs EDGE_COUNT OUTPUT");
  const record={count,graphs:0,modularPrunes:0,patterns:0,square:0,strict_levels:0,distinct:0,candidates:[]};
  record.by_levels=enumerateLevelGraphs(count,(levels,edges)=>{
    const row=squareNetworkCandidates(levels,edges);
    record.graphs++;record.modularPrunes+=Number(row.stats.modular_prune);
    for(const k of ["patterns","square","strict_levels","distinct"])record[k]+=row.stats[k];
    record.candidates.push(...row.candidates.map(candidate=>({...candidate,edges:edges.map(e=>e.slice())})));
  });
  fs.writeFileSync(out,JSON.stringify(record,null,2)+"\n");
}
