import {pathToFileURL} from "node:url";
import {decode,fourCorners,parityCircuit} from "./scan_isomers.mjs";
import {edgeSystem,allLifts} from "../../signed_squared_square_lifts.mjs";

function primitiveQuilts(side, maxTiles, minTypes, budget) {
  const out=new Map(),sky=Array(side).fill(0),tiles=[],freq=new Map();
  let nodes=0,leaves=0,stopped=false;
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  function canonical() {
    const keys=[];
    for(let turn=0;turn<4;++turn)for(let flip=0;flip<2;++flip) {
      const pts=tiles.map(([k,x0,y0])=>{let x=x0,y=y0;if(flip)x=side-x-k;
        for(let j=0;j<turn;j++)[x,y]=[side-y-k,x];
        return [x,y,k].join(",");}).sort();
      keys.push(pts.join(";"));
    }
    return keys.sort()[0];
  }
  function visit(filled) {
    if (nodes++ >= budget){stopped=true;return}
    if (filled===side*side) {
      leaves++;
      if(freq.size<minTypes || tiles.reduce((a,v)=>gcd(a,v[0]),side)!==1)return;
      const key=canonical();
      if(!out.has(key))out.set(key,{data:[tiles.length,side,side,...tiles.map(v=>v[0])],id:"quilt "+side+" / "+out.size});
      return;
    }
    const remaining=maxTiles-tiles.length;
    if(remaining<1 || freq.size+remaining<minTypes)return;
    const y=Math.min(...sky),x=sky.indexOf(y);
    let run=x;while(run<side&&sky[run]===y)run++;
    const maximum=Math.min(run-x,side-y,side-1);
    let maxSquare=0;
    for(let i=0;i<side;i++){
      let top=0;for(let j=i;j<side;j++){
        top=Math.max(top,sky[j]);if(j-i+1>side-top)break;
        maxSquare=Math.max(maxSquare,j-i+1);
      }
    }
    if(side*side-filled > remaining*maxSquare*maxSquare)return;
    for(let k=maximum;k>=1;k--) {
      const before=freq.get(k)||0;
      if(before>=4)continue;
      tiles.push([k,x,y]);freq.set(k,before+1);
      for(let j=x;j<x+k;j++)sky[j]+=k;
      visit(filled+k*k);
      for(let j=x;j<x+k;j++)sky[j]-=k;
      if(before)freq.set(k,before);else freq.delete(k);
      tiles.pop();if(stopped)return;
    }
  }
  visit(0);
  return {side,maxTiles,minTypes,maximumMultiplicity:4,nodes,leaves,stopped,rows:[...out.values()]};
}

function incompatibleEqualSpans(tiles, ids) {
  const groups = new Map(), adjacency = Array.from({length:tiles.length}, () => []);
  for (let i=0; i<tiles.length; ++i) {
    for (const [axis, offset] of [["x",0],["y",2]]) {
      const key=[axis,ids[4*i+offset],ids[4*i+offset+1]].join(",");
      if (!groups.has(key)) groups.set(key, []);
      const group=groups.get(key);
      group.push(i);
      if (group.length===3) return {reason:"three tiled oblongs sharing one span",axis,tiles:group};
      if (group.length===2) {
        adjacency[group[0]].push(i); adjacency[i].push(group[0]);
      }
    }
  }
  // Two distinct oblongs of the same width (or height) must have opposite
  // orientations. An odd cycle of such pairs cannot be oriented.
  const color = Array(tiles.length).fill(-1), parent = Array(tiles.length).fill(-1);
  for (let i=0;i<tiles.length;i++) if (color[i]===-1) {
    color[i]=0; const queue=[i];
    for(let u=0;u<queue.length;u++) {
      const a=queue[u];
      for(const b of adjacency[a]) {
        if(color[b]===-1){color[b]=1-color[a];parent[b]=a;queue.push(b);}
        else if(color[b]===color[a]) {
          const ancestors = new Set();
          for(let j=a;j!==-1;j=parent[j]) ancestors.add(j);
          let common=b;while(!ancestors.has(common))common=parent[common];
          const left=[], right=[];
          for(let j=a;j!==common;j=parent[j])left.push(j);
          for(let j=b;j!==common;j=parent[j])right.push(j);
          const cycle=[...left,common,...right.reverse()];
          if(cycle.length%2!==1 || cycle.length<3)throw Error("invalid orientation cycle");
          for(let j=0;j<cycle.length;j++)if(!adjacency[cycle[j]].includes(cycle[(j+1)%cycle.length]))
            throw Error("invalid cycle edge");
          return {reason:"odd cycle of opposing orientations",cycle};
        }
      }
    }
  }
  return null;
}

function compareFrame(row, limit, excess) {
  const {side,tiles}=decode(row),points=fourCorners(tiles),cases=[];
  for(let choice=0;choice<2**points.length;choice++) {
    const joins=new Map(points.map((p,j)=>[p,(choice>>j)&1]));
    const edges=edgeSystem(side,tiles,joins);
    const impossible=incompatibleEqualSpans(tiles,edges.ids);
    if(impossible){cases.push({impossible});continue;}
    const parity=parityCircuit(tiles,edges,excess);
    if(parity){cases.push({parity});continue;}
    const result=allLifts(side,tiles,limit,excess,joins);
    cases.push({choice,status:result.status,signed:result.signed||0,checked:result.checked||0,
      valid:result.valid||0,boards:result.out||new Map()});
  }
  return cases;
}

export {primitiveQuilts, incompatibleEqualSpans, compareFrame};

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  const [side,maxTiles,minTypes,budget,cap] =
    process.argv.slice(2).map(Number);
  if (![side,maxTiles,minTypes,budget,cap].every(n=>Number.isSafeInteger(n)&&n>0))
    throw Error("Usage: node small_quilts.mjs SIDE MAX_TILES MIN_TYPES NODE_LIMIT LABEL_LIMIT");
  const out=primitiveQuilts(side,maxTiles,minTypes,budget);
  const {rows,...header}=out;
  console.log(JSON.stringify({header,symmetry_classes:rows.length}));
  for(const [index,row] of rows.entries())for(const excess of [0,1]) {
    for(const r of compareFrame(row,cap,excess)) {
      const {boards,...native}=r;
      console.log(JSON.stringify({index,row,excess,...native,boards:boards?[...boards]:[]}));
    }
  }
}
