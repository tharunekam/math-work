import {readFileSync} from "node:fs";
import {oddLayouts,solveAnchoredProfile,solveOddSpecial} from "./replay-one-pair-at-51.mjs";
function ordinaryMasksAtSide(j,side,atlas,withMasks=false){
 const valid=[];const ks=Array.from({length:2*j-1},(_,i)=>i+1).filter(k=>k!==j&&2*k<=side),target=side*side/2;
 if(!Number.isInteger(target))return [];
 const spec=ks.map(k=>[k,k*k]),lo=spec.slice(0,Math.floor(ks.length/2)),hi=spec.slice(Math.floor(ks.length/2)),bs=new Map();
 function scan(parts,cb){
  const n=parts.length,lim=2**n;let prior=0,sum=0,mask=0,count=0;
  for(let q=0;q<lim;q++){const v=q^(q>>>1);if(q){const bit=v^prior,i=31-Math.clz32(bit),step=v&bit?1:-1,k=parts[i][0];sum+=step*parts[i][1];count+=step;mask^=1<<(k-1);}prior=v;if(sum<=target)cb(sum,mask>>>0,count);}
 }
 scan(hi,(s,m,c)=>{if(!bs.has(s))bs.set(s,[]);bs.get(s).push([m,c]);});
 const wanted=new Set(atlas.map(h=>parseInt(h,16)>>>0)),hist={};let all=0;
 scan(lo,(s,m,c)=>{for(const [h,k]of bs.get(target-s)??[]){const n=c+k,mask=(m|h)>>>0;if(n<9||n<=10&&!wanted.has(mask))continue;hist[n]=(hist[n]||0)+1;all++;if(withMasks)valid.push(mask);}});
 return withMasks?valid:{side,all,histogram:hist};
}
function exceptionalMasks(j,side,maximum){
 const target=(side*side-(6*j*j-j))/2,ks=Array.from({length:2*j-1},(_,i)=>i+1).filter(k=>k!==j&&2*k<=side);
 if(!Number.isInteger(target)||target<0||2*j>side)return [];
 const out=[],n=ks.length;
 function visit(i,left,count,mask){
  if(!left){out.push(mask>>>0);return;}
  if(i===n||count===maximum||ks[i]**2>left)return;
  let highest=0;for(let q=n-1;q>=Math.max(i,n-(maximum-count));q--)highest+=ks[q]**2;if(highest<left)return;
  for(let a=i;a<n&&ks[a]**2<=left;a++)visit(a+1,left-ks[a]**2,count+1,mask|(1<<(ks[a]-1)));
 }
 visit(0,target,0,0);return out;
}
const j=16,T=(16*j**3-j)/3;
const atlasJSON=JSON.parse(readFileSync(new URL("../n51-diagonal/consecutive-domino-prefixes-through-34.json",import.meta.url),"utf8"));
const atlas=atlasJSON.stdout.split("\n").filter(s=>s.startsWith("square ")).map(s=>s.split(" ")[1]);
if(atlas.length!==6||!atlas.every(h=>(parseInt(h,16)&2)!==0))throw Error("small ordinary-board atlas mismatch");
const dims=[];
for(let a=18;a*a<T;a+=2){
 const h=Math.floor(Math.sqrt(T-a*a));
 if(h>=2*j&&h*h+a*a===T)throw Error("unexpected two-board representation");
 for(let b=a;a*a+b*b<T;b+=2){
  const e=Math.floor(Math.sqrt(T-a*a-b*b));
  if(e>=2*j && a*a+b*b+e*e===T)dims.push([a,b,e]);
 }
}
const minSpecial=6*j*j-j;
const pure=new Map([...new Set(dims.flatMap(([a,b])=>[a,b]))].map(s=>[s,ordinaryMasksAtSide(j,s,atlas)]));
const possible=dims.filter(([a,b,e])=>pure.get(a).all && pure.get(b).all && e*e>=minSpecial);
if(possible.length!==6 || possible.some(([a,b])=>[a,b].some(s=>(pure.get(s).histogram[9]||pure.get(s).histogram[10]))))throw Error("small board survived");
const results=[];
for(const side of [...new Set(possible.map(q=>q[2]))].sort((a,b)=>a-b)){
 const models=exceptionalMasks(j,side,8),counts={side,models:models.length,shallowExcluded:0,shallowNodes:0,remaining:0,deepExcluded:0,deepNodes:0,open:0};
 for(const m of models){let closed=false;for(const budget of [2000,24000]){
  if(budget===24000)counts.remaining++;
  for(const form of [0,1]){
   const d=oddLayouts(j,form),p=d.cells.filter(([tag])=>(m>>(-tag-1))&1).concat(d.special);
   p.sort((u,v)=>v[1]*v[2]-u[1]*u[2]||u[0]-v[0]);
   const r=solveAnchoredProfile(p,side,{budget,cache:budget===2000?2000:20000});
   counts[budget===2000?"shallowNodes":"deepNodes"]+=r.nodes;
   if(!r.capped&&!r.solution){counts[budget===2000?"shallowExcluded":"deepExcluded"]++;closed=true;break;}
  }
  if(closed)break;
 }if(!closed)counts.open++;}
 results.push(counts);
 if(counts.open)throw Error("unresolved exceptional square at side "+side);
}
console.log(JSON.stringify({twoBoardRepresentations:0,threeBoardRepresentations:dims,possible,results},null,2));

const rawResults=[];
for(const record of results){
 const s=record.side, models=exceptionalMasks(j,s,8);
 const audit={side:s,models:models.length,shallowNodes:0,shallowExcluded:0,remaining:0,deepNodes:0,deepExcluded:0,open:0};
 for(const m of models){
  const scales=[];for(let k=1;k<=31;k++)if((m>>>(k-1))&1)scales.push(k);
  let z=solveOddSpecial(scales,j,2*s,s,5000);audit.shallowNodes+=z.nodes;
  if(!z.capped&&!z.solution){audit.shallowExcluded++;continue;}
  audit.remaining++;z=solveOddSpecial(scales,j,2*s,s,110000);audit.deepNodes+=z.nodes;
  if(!z.capped&&!z.solution)audit.deepExcluded++;else audit.open++;
 }
 if(audit.open)throw Error("unresolved raw inventory");
 rawResults.push(audit);
}console.log(JSON.stringify({rawResults},null,2));
