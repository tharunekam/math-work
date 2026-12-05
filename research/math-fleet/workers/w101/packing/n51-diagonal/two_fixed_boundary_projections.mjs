// Enumerate all interior vertical interval schedules with two fixed, oppositely oriented
// board edges. Resolve each successful schedule into a full horizontal placement.
// Input rows list each boundary tile as [label,width,height], with no x order assumed.
import {readFileSync} from 'node:fs';

function realizeAxis(side,schedule) {
 const height=new Int16Array(side),groups=Array.from({length:side},()=>[]);
 schedule.forEach((rectangle,i)=>groups[rectangle[1]].push(i));
 const used=new Array(schedule.length).fill(false),out=[],dead=new Set();let nodes=0;
 function search(left,mask) {
  nodes++;
  if(!left)return height.every(v=>v===side);
  let x=0;
  for(let j=1;j<side;j++)if(height[j]<height[x])x=j;
  const y=height[x];if(y===side)return false;
  let end=x+1;while(end<side&&height[end]===y)end++;
  const key=mask.toString(36)+":"+String.fromCharCode(...height);if(dead.has(key))return false;
  for(const i of groups[y]){
   if(used[i])continue;
   const [k,start,w,h]=schedule[i];
   if(w>end-x)continue;
   used[i]=true;for(let j=x;j<x+w;j++)height[j]+=h;out.push([k,x,y,w,h]);
   if(search(left-1,mask|1n<<BigInt(i)))return true;
   out.pop();for(let j=x;j<x+w;j++)height[j]-=h;used[i]=false;
  }
  dead.add(key);return false;
 }
 const found=search(schedule.length,0n);
 return {nodes,placements:found?out:null};
}

function twoFixedEdges(side,labels,bottom,top,budget,realize) {
 if(new Set(labels).size!==labels.length || labels.some(k=>!Number.isInteger(k)||k<1) || labels.reduce((a,k)=>a+k*(k+1),0)!==side*side)throw Error("invalid square inventory");
 const occupied=new Set(),releases=new Int16Array(side+1),schedule=[],largest=Math.max(...labels),allLabels=new Set(labels);
 for(const [which,boundary] of [bottom,top].entries()){
  if(boundary.reduce((a,r)=>a+r[1],0)!==side)throw Error("boundary width");
  for(const [k,w,h] of boundary){
   if(!allLabels.has(k)||occupied.has(k)||k!==Math.min(w,h)||Math.abs(w-h)!==1||h>=side||k===largest&&w!==k)throw Error("invalid boundary tile");
   occupied.add(k);
   if(which===0){releases[h]+=w;schedule.push([k,0,w,h]);}
   else {releases[side-h]-=w;schedule.push([k,side-h,w,h]);}
  }
 }
 const ks=labels.filter(k=>!occupied.has(k)).sort((a,b)=>b-a),n=ks.length;
 if(n>30)throw Error("the undetermined interior exceeds 30 tiles");
 const leftSize=n>>1,maskLo=(1<<leftSize)-1,all=(1<<n)-1,cap=(1n<<BigInt(side+1))-1n;
 function makeHalf(values,reverse){const table=new Array(1<<values.length);table[0]=reverse?1n<<BigInt(side):1n;
  for(let m=1;m<table.length;m++){const low=m&-m,k=values[31-Math.clz32(low)],base=table[m^low];
   if(reverse)table[m]=base|base>>BigInt(k)|(k===largest?0n:base>>BigInt(k+1));
   else table[m]=(base|base<<BigInt(k)|(k===largest?0n:base<<BigInt(k+1)))&cap;
  }return table;
 }
 const lo=makeHalf(ks.slice(0,leftSize),false),hi=makeHalf(ks.slice(leftSize),true),shift=Array.from({length:side+1},(_,i)=>BigInt(side-i));
 function possible(m,w){return w>=0&&w<=side&&Boolean(lo[m&maskLo]&(hi[m>>>leftSize]>>shift[w]));}
 const dead=new Set();let nodes=0,axisCompletions=0,geometricNodes=0,cacheHits=0,limited=false,solution=null;
 function fill(y,need,rem,start){
  if(need===0)return advance(y,rem);
  const allowed=rem&(-1<<start);if(!allowed||!possible(allowed,need))return false;
  for(let bits=allowed;bits;bits&=bits-1){
   const low=bits&-bits,i=31-Math.clz32(low),k=ks[i];
   for(let w=k;w<=k+(k===largest?0:1);w++){const h=2*k+1-w;
    if(w>need||y+h>=side)continue;
    releases[y+h]+=w;schedule.push([k,y,w,h]);
    if(fill(y,need-w,rem^low,i+1))return true;
    schedule.pop();releases[y+h]-=w;if(limited)return false;
   }
  }
  return false;
 }
 function advance(previous,rem){
  if(++nodes>budget){limited=true;return false;}
  let y=previous+1;while(y<side&&!releases[y])y++;
  if(y===side){if(rem||releases[side]!==0)return false;axisCompletions++;const r=realize(side,schedule);geometricNodes+=r.nodes;if(r.placements){solution=r.placements;return true;}return false;}
  if(releases[y]<0||!rem)return false;
  let free=0,key=rem+":"+y+":";
  for(let j=y;j<side;j++)if(releases[j]){free+=releases[j];if(!possible(rem,free))return false;key+=String.fromCharCode(j,releases[j]+side);}
  if(free!==0)throw Error("unexpected terminal capacity");
  if(dead.has(key)){cacheHits++;return false;}
  const before=axisCompletions,found=fill(y,releases[y],rem,0);
  if(!found&&!limited&&before===axisCompletions&&dead.size<70000)dead.add(key);
  return found;
 }
 const found=advance(0,all);
 return {status:found?"witness":limited?"partial":"excluded",nodes,axisCompletions,geometricNodes,cacheHits,solution};
}

export {realizeAxis,twoFixedEdges};

if (process.argv[1] && import.meta.url.endsWith(process.argv[1])) {
 const record=JSON.parse(readFileSync(process.argv[2],"utf8"));
 const limit=Number(process.argv[3]??1000000);
 console.log(JSON.stringify(twoFixedEdges(record.side,record.labels,record.bottom,record.top,limit,realizeAxis)));
}
