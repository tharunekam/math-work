import {readFileSync} from "node:fs";
import {pathToFileURL} from "node:url";
import {frontierGroups, componentCharges, frontierKey} from "./frontier_groups.mjs";
import {prefixEnergy} from "./prefix_energy.mjs";
import {stripeMasks} from "./stripe_masks.mjs";
import {realizeAxis} from "../n51-diagonal/two_fixed_boundary_projections.mjs";

// Enumerate all first-axis interval schedules whose starts lie in the given
// windows. A separate skyline reconstruction leaves the other axis free.
export function largeWindow(side,tiles,radius,{axis="y",budget=200000,freeLabels=[],stripes=true,components=true,hintOrder=false,orderSeed=1,energy=true,cacheLimit=60000}={}) {
  if(!Number.isSafeInteger(side)||side<1||!Number.isSafeInteger(radius)||radius<0||
      !["x","y"].includes(axis)||!Number.isSafeInteger(budget)||budget<1) throw Error("Invalid bounds");
  const sorted=tiles.slice().sort((a,b)=>b[0]-a[0]);
  const labels=sorted.map(t=>t[0]), n=labels.length, at=axis==="x"?1:2;
  if(n>64||new Set(labels).size!==n||labels.some(k=>!Number.isSafeInteger(k)||k<=0)||
      labels.reduce((a,k)=>a+k*(k+1),0)!==side*side)throw Error("Invalid inventory");
  const bits=labels.map((_,i)=>1n<<BigInt(i)), id=new Map(bits.map((v,i)=>[v,i]));
  const all=(1n<<BigInt(n))-1n, cap=(1n<<BigInt(side+1))-1n;
  const free = new Set(freeLabels);
  if (free.size !== freeLabels.length || [...free].some(k => !labels.includes(k))) throw Error("Invalid unrestricted labels");
  const lo=sorted.map(t=>free.has(t[0]) ? 0 : Math.max(0,t[at]-radius));
  const hi=sorted.map(t=>free.has(t[0]) ? side-t[0] : Math.min(side-t[0],t[at]+radius));
  const start=new BigUint64Array(side),expired=new BigUint64Array(side),due=new BigUint64Array(side);
  const eligibleAcross=new BigUint64Array(side), guaranteed=Array.from({length:side},()=>new BigUint64Array(side));
  for(let j=0;j<n;j++) {
    if(lo[j]>hi[j])return {status:"excluded",reason:"empty start window",nodes:0};
    const bit=bits[j];
    due[hi[j]]|=bit;
    for(let y=0;y<side;y++) {
      if(lo[j]<=y&&y<=hi[j])start[y]|=bit;
      if(hi[j]<y)expired[y]|=bit;
      if(lo[j]<=y&&y<hi[j]+labels[j]+1)eligibleAcross[y]|=bit;
      for(let t=Math.max(hi[j],y);t<Math.min(side,Math.max(lo[j],y)+labels[j]);t++)
        guaranteed[y][t]|=bit;
    }
  }
  // With an incomplete search budget, visit plausible starting rows first.
  // The child retains only the as-yet unvisited labels, so each subset is still
  // enumerated once even when different rows use a different permutation.
  let state=orderSeed>>>0;
  const random=()=>((state=(Math.imul(1664525,state)+1013904223)>>>0)/4294967296);
  const orderAt=hintOrder?Array.from({length:side},(_,y)=>{
    const keys=sorted.map((t,j)=>[j,Math.abs(t[at]-y)+random()*Math.max(3,radius*.55)]);
    keys.sort((a,b)=>a[1]-b[1]||a[0]-b[0]);
    return keys.map(([j])=>bits[j]);
  }):[];
  const widthAt=sorted.map(t=>axis==="x"?t[4]:t[3]);
  const compatible=stripeMasks(labels);
  const areaPossible=prefixEnergy(side,labels,lo,hi);
  let energyCuts=0;
  let stripeCuts=0, componentCuts=0;
  const profiles=new Map([[0n,{sums:1n,small:0,count:0}]]);
  function profile(mask) {
    const cached=profiles.get(mask);
    if(cached)return cached;
    const bit=mask&-mask,k=labels[id.get(bit)], prior=profile(mask^bit);
    const result={sums:(prior.sums|(prior.sums<<BigInt(k))|(prior.sums<<BigInt(k+1)))&cap,
                  small:prior.small+k,count:prior.count+1};
    if(profiles.size<cacheLimit)profiles.set(mask,result);
    return result;
  }
  const can=(mask,gap)=>gap>=0&&gap<=side&&!!((profile(mask).sums>>BigInt(gap))&1n);
  const releases=new Int16Array(side+1),trace=[],dead=new Set();
  let nodes=0, fillNodes=0, limited=false,schedules=0,geometryNodes=0,witness=null;
  function fill(y,gap,remaining,allowed,fixedX,fixedY) {
    if(++fillNodes>budget){limited=true;return false;}
    if(!gap)return event(y,remaining,fixedX,fixedY);
    const avail=start[y]&remaining&allowed,urgent=remaining&due[y];
    if((urgent&~avail)||profile(urgent).small>gap||!can(avail,gap))return false;
    let cursor=0;
    for(let scan=avail;scan;){
      let bit=scan&-scan;
      if(hintOrder){
        while(!(scan&orderAt[y][cursor]))cursor++;
        bit=orderAt[y][cursor++];
      }
      scan ^= bit;
      const j=id.get(bit),k=labels[j], preferred=hintOrder?widthAt[j]:k;
      for(const w of [preferred,2*k+1-preferred]){
        const h=2*k+1-w;
        if(w>gap||y+h>side)continue;
        trace.push([k,y,w,h]);releases[y+h]+=w;
        const xCharge=(h%2===0)?fixedX|bit:fixedX;
        const yCharge=(h%2===1)?fixedY+(y%2?-w/2:w/2):fixedY;
        if(fill(y,gap-w,remaining^bit,scan,xCharge,yCharge))return true;
        releases[y+h]-=w;trace.pop();
        if(limited)return false;
      }
    }
    return false;
  }
  function event(y,remaining,fixedX,fixedY) {
    nodes++;
    let groups;
    if(stripes){
      const frontier = components ? (allowed,offset) => {
        groups=frontierGroups(y,trace);
        return componentCharges(groups,y,offset,allowed);
      } : undefined;
      if(!compatible(remaining,fixedX,fixedY,frontier)){
        if(groups) componentCuts++; else stripeCuts++;
        return false;
      }
    }
    let next=y+1;
    while(next<side && releases[next]===0)next++;
    if(next===side){
      if(remaining||releases[side]!==side)return false;
      schedules++;
      const solution=realizeAxis(side,trace);
      geometryNodes+=solution.nodes;
      if(solution.placements){
        witness=axis==="y"?solution.placements:solution.placements.map(([k,x,y,w,h])=>[k,y,x,h,w]);
        return true;
      }
      return false;
    }
    if(!remaining||(remaining&expired[next]))return false;
    let available=0, area=0;
    for(let i=next;i<side;i++){
      available+=releases[i];
      area+=available;
      if(energy&&(i+1)%8===0&&!areaPossible(remaining,next,i+1,area)){energyCuts++;return false;}
      const forced=remaining&guaranteed[next][i];
      const optional=remaining&eligibleAcross[i]&~forced,p=profile(forced);
      const rest=available-p.small;
      let feasible=false;
      for(let extra=0;extra<=p.count&&extra<=rest;extra++)
        if(can(optional,rest-extra)){feasible=true;break;}
      if(!feasible)return false;
    }
    const key=remaining.toString(36)+"/"+next+"/"+String.fromCharCode(...releases.slice(next))+(stripes?"/"+fixedX.toString(36)+"/"+fixedY:"")+(groups?"/"+frontierKey(groups):"");
    if(dead.has(key))return false;
    const previous=schedules, found=fill(next,releases[next],remaining,remaining,fixedX,fixedY);
    if(!found&&!limited&&previous===schedules&&dead.size<cacheLimit)dead.add(key);
    return found;
  }
  fill(0,side,all,all,0n,0);
  return {status:witness?"witness":limited?"partial":"excluded",axis,radius,budget,
          nodes,fillNodes,schedules,geometryNodes,stripeCuts,componentCuts,energyCuts,subsetProfiles:profiles.size,witness};
}
if(process.argv[1] && pathToFileURL(process.argv[1]).href===import.meta.url){
  const [path,axis,radius,budget]=process.argv.slice(2),record=JSON.parse(readFileSync(path,"utf8"));
  const {side,coordinates,after}=record;
  const seed=coordinates.map(([k,x,y,w,h])=>[k,Math.max(0,Math.min(side-w,x-after.x)),
                                              Math.max(0,Math.min(side-h,y-after.y)),w,h]);
  console.log(JSON.stringify(largeWindow(side,seed,+radius,{axis,budget:+budget})));
}
