import {axisProfiles,rectangleCompletion} from "../straight-cut/complete-search.mjs";
import {expandBoundary} from "../joint-line-domains/search.mjs";
import {buildLineTable,projectTwoAxes} from "../joint-line-domains/line-domains.mjs";
import {scoreAll} from "./perimeter.mjs";
function fitOriginWindow(S,L,B,A,bounds,targets,r,axisProfiles,expandBoundary,solve,cap=2000){
 const index=new Map(L.map((v,i)=>[v,i])),lookup=targets.map(t=>new Map(t.map(q=>[q[0],q]))),out={radius:r,frames:0,symmetries:0,orders:[0,0],perimeters:0,geometryNodes:0,open:[],answer:null};
 function trans(p,sym){let[k,x,y,w,h]=p;if(sym&4)[x,y,w,h]=[y,x,h,w];if(sym&1)x=S-x-w;if(sym&2)y=S-y-h;return[k,x,y,w,h];}
 function coords(c1,c2,a){const t=[];for(const [s,c]of[c1,c2].entries()){let z=0;for(const v of c){const k=L[v>>1],n=k+v%2,u=2*k+1-n;t.push(a?[k,z,s?S-n:0,u,n]:[k,s?S-n:0,z,n,u]);z+=u;}}return t;}
 for(const [id,list]of bounds){if(!list.some(x=>x<=r))continue;out.frames++;const Q=A[id],all=[0,1].map(a=>axisProfiles(S,L,B,Q,a,100000,100000).kept.map(e=>[e[0],e[1],coords(e[0],e[1],a)]));
  for(let k=0;k<list.length;k++)if(list[k]<=r){out.symmetries++;const seed=lookup[k>>3],sym=k%8;function pass(k,x,y,w,h){const t=trans([k,x,y,w,h],sym),q=seed.get(k);return Math.max(Math.abs(t[1]-q[1]),Math.abs(t[2]-q[2]))<=r;}
   const dirs=all.map((rows,a)=>rows.filter(q=>q[2].every(t=>pass(...t))));for(let a=0;a<2;a++)out.orders[a]+=dirs[a].length;for(const l of dirs[0])for(const h of dirs[1]){const bs=[l[0],l[1],h[0],h[1]],p=expandBoundary(S,L,bs);if(!p)continue;out.perimeters++;const z=solve(S,S,p.p,p.r,cap,pass);out.geometryNodes+=z.nodes;if(z.limit)out.open.push({id,k,edges:bs});if(z.answer){out.answer=z.answer.map(t=>trans(t,sym));out.seed=k>>3;return out;}}}}
 return out;
}
function resolveNearWindow(side,labels,frames,goals,pending,radius,cap,helpers) {
 const [expandBoundary,tableFor,project,corner]=helpers;
 const tables=new Map(),out={tested:0,projectionClosed:0,geometryClosed:0,nodes:0,unresolved:[],answer:null};
 for(const v of pending){const q=expandBoundary(side,labels,v.edges);if(!q)throw Error("invalid perimeter");
  const key=q.r.join(",");if(!tables.has(key)){if(tables.size>=6)tables.delete(tables.keys().next().value);tables.set(key,tableFor(q.r,side));}
  const eligibility=project(side,side,q.p,q.r,tables.get(key));out.tested++;if(!eligibility.feasible){out.projectionClosed++;continue;}
  const seed=goals[v.k>>3],orientation=v.k%8,lookup=new Map(seed.map(t=>[t[0],t]));
  function transform([label,x,y,w,h]){if(orientation&4)[x,y,w,h]=[y,x,h,w];if(orientation&1)x=side-x-w;if(orientation&2)y=side-y-h;return [label,x,y,w,h];}
  function within(k,x,y,w,h){if(!eligibility.allowed(k,x,y,w,h))return false;
   const t=transform([k,x,y,w,h]),g=lookup.get(k);return Math.max(Math.abs(g[1]-t[1]),Math.abs(g[2]-t[2]))<=radius;}
  const search=corner(side,side,q.p,q.r,cap,within);out.nodes+=search.nodes;
  if(search.answer){out.answer=search.answer.map(transform);out.seed=v.k>>3;return out;}
  if(search.limit)out.unresolved.push(v);else out.geometryClosed++;}
 return out;}
export function verify(inputs,targets,radius=240){const labels=inputs.labels,roots=inputs.rootCodes,frames=[];for(const [id,q] of inputs.frames)frames[id]=q;const bounds=scoreAll(inputs,targets);const goals=targets.map(v=>v.tiles);const stage1=fitOriginWindow(376,labels,roots,frames,bounds,goals,radius,axisProfiles,expandBoundary,rectangleCompletion,1200);const stage2=resolveNearWindow(376,labels,frames,goals,stage1.open,radius,9000,[expandBoundary,buildLineTable,projectTwoAxes,rectangleCompletion]);return {stage1,stage2};}
