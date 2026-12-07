import {readFileSync} from "node:fs";
import {relaxGeometry,validateCells} from "./reference-skyline.mjs";

function linePartitions(rows) {
 const points=rows.map(t=>[2*t[1]+t[3],2*t[2]+t[4]]),n=points.length;
 const gcd=(a,b)=>b?gcd(b,a%b):a, dirs=new Map([["1,0",[1,0]]]);
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  let x=points[i][1]-points[j][1], y=points[j][0]-points[i][0];
  if(!x&&!y)throw Error("coincident centers");
  if(y<0||(y===0&&x<0)){x=-x;y=-y;}const g=gcd(Math.abs(x),Math.abs(y));x/=g;y/=g;dirs.set(x+","+y,[x,y]);
 }
 const cross=(p,q)=>p[0]*q[1]-p[1]*q[0];
 const axes=[...dirs.values()].sort((a,b)=>-Math.sign(cross(a,b)));
 const bank=new Map();for(let j=0;j<axes.length;j++){
  const a=axes[j],b=axes[j+1]??[-1,0],X=a[0]+b[0],Y=a[1]+b[1];
  if(!X&&!Y)throw Error("no interior test direction");
  const v=points.map(p=>p[0]*X+p[1]*Y),idx=v.map((_,i)=>i).sort((a,b)=>v[a]-v[b]);
  if(new Set(v).size!==n)throw Error("test direction is not regular");
  for(let k=1;k<n;k++){
   const h=v[idx[k-1]]+v[idx[k]],r=v.map(z=>Number(2*z<h));
   if(r[0])for(let h=0;h<n;h++)r[h]=1-r[h];
   const key=r.join("");if(!bank.has(key))bank.set(key,{normal:[X,Y],twice_threshold:h,groups:r});
  }
 }
 return {critical:axes.length,partitions:[...bank.values()]};
}

function pairPartitions(rows) {
 const pts=rows.map(t=>[2*t[1]+t[3],2*t[2]+t[4]]),n=pts.length,all=new Set();
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  const [a,b]=pts[i],u=pts[j][0]-a,v=pts[j][1]-b;
  const vals=pts.map(([x,y])=>u*(y-b)-v*(x-a)),on=pts.map((_,k)=>k).filter(k=>vals[k]===0).sort((r,s)=>(pts[r][0]-pts[s][0])*u+(pts[r][1]-pts[s][1])*v);
  for(const orient of [on,on.slice().reverse()])for(let k=0;k<=on.length;k++){
   const r=vals.map(z=>Number(z<0));
   for(let h=0;h<k;h++)r[orient[h]]=1;
   if(r.every(z=>z===r[0]))continue;
   if(r[0])for(let t=0;t<n;t++)r[t]=1-r[t];
   all.add(r.join(""));
  }
 }
 return all;
}

const read=p=>JSON.parse(readFileSync(new URL(p,import.meta.url),"utf8"));
const expected=read("line-separated-repairs.json"),base=read("near-134-packed.json").exact134.placed;
function shift(rows,key,side){return rows.map(([k,x,y,w,h],i)=>[k,x+3*side*key[i],y+3*side*key[i],w,h]);}
const {critical,partitions}=linePartitions(base),independent=pairPartitions(base);
if(critical!==expected.distinct_direction_boundaries||partitions.length!==expected.unoriented_cuts||independent.size!==partitions.length)throw Error("partition count mismatch");
let total=0,worst=0;
for(let i=0;i<partitions.length;i++){
 const k=partitions[i].groups,key=k.join("");
 if(!independent.has(key))throw Error("independent census mismatch");
 const r=relaxGeometry(shift(base,k,134),[21],[],134,200000),ref=expected.partitions[i];
 if(r.capped||r.solution||key!==ref.sides||r.nodes!==ref.nodes||r.depth!==ref.depth)throw Error("partition search mismatch "+key);
 total+=r.nodes;worst=Math.max(worst,r.nodes);
}
if(total!==expected.total_nodes||worst!==expected.largest_case_nodes)throw Error("totals mismatch");
const controls=[];
for(const a of read("n39-six-anchor-label-trades.json").positiveAnchors){
 const known=a.tiles.slice(0,-1),p=linePartitions(known),r=p.partitions[Math.floor(p.partitions.length/2)];
 const z=relaxGeometry(shift(known,r.groups,58),[a.tiles.at(-1)[0]],[],58,500000);
 if(!z.solution||z.capped)throw Error("positive control");
 controls.push([a.mask,p.critical,p.partitions.length,z.nodes,validateCells(z.solution,a.tiles.map(v=>v[0]),58)]);
}
if(JSON.stringify(controls)!==JSON.stringify(expected.positive_controls))throw Error("control replay differs");
console.log(JSON.stringify({cuts:partitions.length,nodes:total,controls}));
