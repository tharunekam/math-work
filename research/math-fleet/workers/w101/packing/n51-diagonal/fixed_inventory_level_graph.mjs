import fs from "node:fs";
import {fileURLToPath} from "node:url";
import {adjugate} from "./raw_oblong_level_graphs.mjs";
import {recoverCoordinates} from "./rectangle_interval_squares.mjs";

export function boardLevelGraph(tiles,axis=1) {
  const start=1+axis,span=3+axis;
  const levels=[...new Set(tiles.flatMap(t=>[t[start],t[start]+t[span]]))].sort((a,b)=>a-b);
  return {levels,edges:tiles.map(t=>[levels.indexOf(t[start]),levels.indexOf(t[start]+t[span])])};
}

/** All original-oblong placements on one prescribed ordered level graph,
 * with physical square side S and a prescribed set of labels. Perpendicular
 * contacts and coordinates are unrestricted.
 */
export function fixedInventoryGraph(side,levels,edges,labels) {
  const V=levels,E=edges.length,top=V-1,interior=V-2;
  const stats={initialPrune:null,coordinateVectors:0,searchNodes:0,matchingPrunes:0,
    signSearches:0,drawings:0,drawingNodes:0};
  if(!Number.isInteger(side)||side<=0||new Set(labels).size!==labels.length||E!==labels.length||
     labels.some(k=>!Number.isInteger(k)||k<1)||labels.reduce((s,k)=>s+k*(k+1),0)!==side*side)
    throw Error("Invalid label inventory or side");
  let witness=null;
  const fail=reason=>{stats.initialPrune=reason;return {stats,witness};};
  const incoming=Array.from({length:V},()=>[]),outgoing=Array.from({length:V},()=>[]),parallel=new Map();
  for(let e=0;e<E;e++){
    const [u,v]=edges[e];
    if(!Number.isInteger(u)||!Number.isInteger(v)||u<0||u>=v||v>top)throw Error("Invalid ordered edge");
    outgoing[u].push(e);incoming[v].push(e);const key=u+"/"+v;
    parallel.set(key,1+(parallel.get(key)??0));
    if(parallel.get(key)>2)return fail("parallel");
  }
  if(incoming.slice(1).some(es=>!es.length)||outgoing.slice(0,-1).some(es=>!es.length))return fail("flow");
  const M=Array.from({length:interior},()=>Array(interior).fill(0)),boundary=Array(interior).fill(0);
  for(const [u,v]of edges){
    if(u)M[u-1][u-1]++;if(v!==top)M[v-1][v-1]++;
    if(u&&v!==top){M[u-1][v-1]--;M[v-1][u-1]--;}
    if(u&&v===top)boundary[u-1]++;
  }
  const {det,adj}=adjugate(M);
  const slope=[0,...adj.map(row=>row.reduce((s,v,j)=>s+v*boundary[j],0)),det];
  const force=Array.from({length:V},(_,v)=>edges.map(([a,b])=>
    v===0||v===top?0:(a&&a!==top?adj[v-1][a-1]:0)-(b!==top?adj[v-1][b-1]:0)));
  // The final current at the top equals the specified side. For fixed
  // heights this is one signed subset sum in the edge orientations.
  const topCoefficient=(incoming[top].length-1)*det-incoming[top].reduce((z,e)=>z+slope[edges[e][0]],0);
  const demand=topCoefficient*side;
  const weights=edges.map(([u,v],e)=>incoming[top].reduce((z,t)=>z+force[edges[t][0]][e],0)-(v===top?det:0));
  const total=weights.reduce((z,k)=>z+Math.abs(k),0);
  if(Math.abs(demand)>total)return fail("top-current interval");
  function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
  const divisor=weights.reduce((z,k)=>gcd(z,Math.abs(k)),0);
  if(divisor){
    const target=(total-Math.abs(demand))/(2*divisor);
    if(!Number.isInteger(target))return fail("top-current congruence");
    if(target<=64000){
      const cap=(1n<<BigInt(target+1))-1n;
      let possible=1n;
      for(const k of weights){
        const v=Math.abs(k)/divisor;
        if(v<=target)possible=(possible|(possible<<BigInt(v)))&cap;
      }
      if(!(possible&(1n<<BigInt(target))))return fail("top-current subset");
    }
  }
  const nodeRange=slope.map((m,j)=>{const delta=force[j].reduce((s,x)=>s+Math.abs(x),0);
    return [Math.ceil((m*side-delta)/det),Math.floor((m*side+delta)/det)];});
  const present=new Set(labels),maxK=Math.max(...labels),heightCapacity=new Int8Array(maxK+2);
  for(let h=1;h<heightCapacity.length;h++)heightCapacity[h]=Number(present.has(h))+Number(present.has(h-1));
  const edgeRange=edges.map(([u,v])=>{
    const a=(slope[v]-slope[u])*side,delta=force[v].reduce((s,x,i)=>s+Math.abs(x-force[u][i]),0);
    return [Math.max(1,Math.ceil((a-delta)/det)),Math.min(maxK+1,Math.floor((a+delta)/det))];
  });
  const y=new Int32Array(V).fill(-1);y[0]=0;y[top]=side;
  const ranges=edges.map(([u,v],e)=>[Math.max(edgeRange[e][0],nodeRange[v][0]-nodeRange[u][1]),
    Math.min(edgeRange[e][1],nodeRange[v][1]-nodeRange[u][0])]);
  function matching(){
    const intervals=edges.map(([u,v],e)=>{
      let low=y[v]>=0?y[v]:nodeRange[v][0],high=y[v]>=0?y[v]:nodeRange[v][1];
      low-=y[u]>=0?y[u]:nodeRange[u][1];high-=y[u]>=0?y[u]:nodeRange[u][0];
      return [Math.max(ranges[e][0],low)-1,Math.min(ranges[e][1],high)];
    });
    intervals.sort((a,b)=>a[1]-b[1]);
    const unused=new Set(labels);
    for(const [lo,hi]of intervals){
      let found=false;
      for(let k=Math.max(1,lo);k<=hi;k++)if(unused.delete(k)){found=true;break;}
      if(!found)return false;
    }
    return true;
  }
  if(!matching())return fail("interval matching");
  function draw(){
    stats.coordinateVectors++;
    const height=edges.map(([u,v])=>y[v]-y[u]);
    const groups=Array.from({length:maxK+2},()=>[]);
    for(let e=0;e<E;e++)groups[height[e]].push(e);
    const sign=new Int8Array(E),unresolved=[];let minus=0;
    for(let h=1;h<=maxK+1;h++){
      const g=groups[h],plus=g.length-minus;
      if(plus<0||plus>1||minus<0||minus>1||plus>Number(present.has(h)))return;
      if(g.length===2)unresolved.push(g);
      else if(g.length===1)sign[g[0]]=plus?1:-1;
      minus=Number(present.has(h))-plus;
    }
    if(minus)return;
    function orient(i) {
      stats.signSearches++;
      if(i<unresolved.length){
        const [a,b]=unresolved[i];
        for(const flip of [-1,1]){
          sign[a]=flip;sign[b]=-flip;if(orient(i+1))return true;
        }
        return false;
      }
      const balance=new Int32Array(V),schedule=[];
      for(let e=0;e<E;e++){
        const [u,v]=edges[e],h=height[e],w=h+sign[e];
        balance[u]+=w;balance[v]-=w;schedule.push([Math.min(w,h),y[u],w,h]);
      }
      if(balance[0]!==side||balance[top]!==-side||balance.slice(1,-1).some(z=>z!==0))return false;
      stats.drawings++;
      const [layout,nodes]=recoverCoordinates(side,side,schedule);
      stats.drawingNodes+=nodes;
      if(layout){witness=layout;return true;}return false;
    }
    return orient(0);
  }
  const counts=new Int8Array(maxK+2);
  function candidates(j){
    let [lo,hi]=nodeRange[j];
    for(let v=0;v<j;v++)if(y[v]>=0)lo=Math.max(lo,y[v]+j-v);
    for(let v=j+1;v<V;v++)if(y[v]>=0)hi=Math.min(hi,y[v]-v+j);
    const known=[];
    for(const e of incoming[j])if(y[edges[e][0]]>=0)known.push([e,y[edges[e][0]],1]);
    for(const e of outgoing[j])if(y[edges[e][1]]>=0)known.push([e,y[edges[e][1]],-1]);
    const values=[];
    for(let k=lo;k<=hi;k++){
      let allowed=true;const added=[];
      for(const [e,other,mul]of known){
        const h=mul*(k-other);
        if(h<ranges[e][0]||h>ranges[e][1]||counts[h]>=heightCapacity[h]){allowed=false;break;}
        counts[h]++;added.push(h);
      }
      for(const h of added)counts[h]--;
      if(allowed)values.push([k,added]);
    }
    return values;
  }
  for(let e=0;e<E;e++)if(edges[e][0]===0&&edges[e][1]===top){
    if(side>=heightCapacity.length||++counts[side]>heightCapacity[side])return fail("terminal height");
  }
  function visit(left){
    stats.searchNodes++;
    if(!left)return draw();
    let chosen=-1,opts=null;
    for(let v=1;v<top;v++)if(y[v]===-1){
      const a=candidates(v);if(!a.length)return false;
      if(!opts||a.length<opts.length){chosen=v;opts=a;}
    }
    for(const [value,extra]of opts){
      y[chosen]=value;for(const h of extra)counts[h]++;
      if(matching()){if(visit(left-1))return true;}else stats.matchingPrunes++;
      for(const h of extra)counts[h]--;y[chosen]=-1;
    }
    return false;
  }
  visit(interior);
  return {stats,witness};
}

if(process.argv[1]===fileURLToPath(import.meta.url)){
  const {side,levels,edges,labels}=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
  console.log(JSON.stringify(fixedInventoryGraph(side,levels,edges,labels)));
}
