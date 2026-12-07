import fs from "node:fs";
import path from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { subrectangles, geometryKey } from "./exchange_rectangular_subassemblies.mjs";

export function gatherSmallRectangles(T,maxLabel=48,maxSide=140){
 const tiles=T.filter(t=>t[0]<=maxLabel&&t[3]<=maxSide&&t[4]<=maxSide);
 if(tiles.length<2)return [];
 const left=[...new Set(tiles.map(t=>t[1]))],right=[...new Set(tiles.map(t=>t[1]+t[3]))],out=[];
 for(const x of left)for(const r of right){const w=r-x;if(w<1||w>maxSide)continue;
  const A=tiles.filter(t=>x<=t[1]&&t[1]+t[3]<=r).sort((a,b)=>a[2]+a[4]-b[2]-b[4]),bottom=[...new Set(A.map(t=>t[2]))];
  if(A.length<2)continue;
  for(const y of bottom){let area=0,inside=[];
   for(let i=0;i<A.length;){let next=i+1,top=A[i][2]+A[i][4];while(next<A.length&&A[next][2]+A[next][4]===top)next++;
    if(top-y>maxSide)break;
    if(top>y){for(let j=i;j<next;j++){const t=A[j];if(t[2]<y)continue;area+=t[3]*t[4];inside.push(t);}
     if(inside.length>=2&&area===w*(top-y))out.push({w,h:top-y,T:inside.map(([k,a,b,c,d])=>[k,a-x,b-y,c,d])});
    }i=next;
   }}
 }return out;
}

export function joinRectangles(side,initial,donors,subrectangles,cap=300000,includePool=false){
 const shapes=new Set(),compatible=new Map(),states=[],found=new Map(),buckets=new Map(),seen=new Map(),mask=T=>T.reduce((m,t)=>m|1n<<BigInt(t[0]-1),0n),full=(1n<<48n)-1n;
 let cursor=0,joins=0,capped=false;const key=(w,h)=>Math.min(w,h)+"/"+Math.max(w,h);
 function target(w,h,m){const s=key(w,h);if(!compatible.has(s))compatible.set(s,new Set());compatible.get(s).add(m);}
 for(const T of Object.values(initial)){const m=mask(T);for(const r of subrectangles(side,T)){let old=r.tiles.reduce((s,i)=>s|1n<<BigInt(T[i][0]-1),0n);target(r.w,r.h,full^(m^old));}
  for(const [k,x,y,w,h] of T)target(w,h,full^(m^(1n<<BigInt(k-1))));}
 target(side,side,full);
 function add(w,h,m,T,parts){const transposed=w>h;if(transposed)[w,h]=[h,w];if(w>side||h>side||capped)return;
  const s=key(w,h),code=m.toString(16),u=s+"|"+code;if(seen.has(u))return;
  if(states.length>=cap){capped=true;return;}seen.set(u,states.length);states.push({w,h,m,T,parts,transposed});}
 for(let k=1;k<=48;k++)add(k,k+1,1n<<BigInt(k-1),[[k,0,0,k,k+1]],null);
 for(const d of donors)if(d.T.every(t=>t[0]<=48))add(d.w,d.h,mask(d.T),d.T,null);
 for(const T of Object.values(initial))for(const r of subrectangles(side,T)){const d=r.tiles.map(i=>T[i]).map(([k,x,y,w,h])=>[k,x-r.x,y-r.y,w,h]);add(r.w,r.h,mask(d),d,null);}
 while(cursor<states.length&&!capped){let i=cursor++,p=states[i];
  for(const [edge,depth] of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
   let list=buckets.get(edge);if(!list){list=[];buckets.set(edge,list);}
   for(const [j,other] of list){joins++;if(depth+other>side||p.m&states[j].m)continue;add(edge,depth+other,p.m|states[j].m,null,[i,j,edge,depth]);if(capped)break;}
   list.push([i,depth]);if(capped)break;
  }
 }
 function layout(i){const p=states[i];let T;
  if(p.T)T=p.T;else{const [a,b,w,d]=p.parts;T=[];for(const [j,offset] of [[a,0],[b,d]])for(let [k,x,y,c,h] of layout(j)){if(states[j].w!==w)[x,y,c,h]=[y,x,h,c];T.push([k,x,y+offset,c,h]);}}
  return p.transposed?T.map(([k,x,y,w,h])=>[k,y,x,h,w]):T;
 }
 let direct=[];for(let i=0;i<states.length;i++){const p=states[i],s=key(p.w,p.h),rows=compatible.get(s);if(!rows)continue;
  let ok=false;for(const m of rows)if(!(p.m&~m)){ok=true;break;}if(!ok)continue;
  const T=layout(i),id=s+"/"+p.m.toString(16);found.set(id,{w:p.w,h:p.h,T});
  if(p.w===side&&p.h===side)direct.push({mask:p.m.toString(16),tiles:T});
 }
 const result={states:states.length,closed:!capped,joins,donors:[...found.values()],direct};
 if(includePool)result.pool=states.map(o=>({...o,m:o.m.toString(16)}));
 return result;
}

function moduleClosure(side,initial,cut,canonicalKey,options={}){
 const max=options.maxLabel??48,limit=options.limit??30000,geometryLimit=options.geometryLimit??100000,patterns=new Map(),states=[],byMask=new Map(),seen=new Set(),parents=new Map(),metrics={sources:0,modules:0,compatible:0,positions:0,rounds:0};
 const bit=k=>1n<<BigInt(k-1),mask=T=>T.reduce((s,t)=>s|bit(t[0]),0n),shape=(w,h)=>Math.min(w,h)+"/"+Math.max(w,h);
 function pieces(T){let all=cut(side,T);return all.concat(T.map(([k,x,y,w,h],i)=>({x,y,w,h,tiles:[i]})));}
 function add(T,parent){const ordered=T.slice().sort((a,b)=>a[0]-b[0]),m=mask(T),str=m.toString(16),key=canonicalKey(side,ordered);
  if(seen.has(key)||states.length>=geometryLimit)return false;
  const group=byMask.get(str)??0;if(group>=(options.perMask??8))return false;
  if(!group&&byMask.size>=limit)return false;seen.add(key);byMask.set(str,group+1);const rec={T:ordered,m,key:str};states.push(rec);if(!group)parents.set(str,{parent,T:ordered});return true;}
 function record(w,h,m,T){
  const key=shape(w,h),norm=w>h?T.map(([k,x,y,c,d])=>[k,y,x,d,c]):T;
  let tab=patterns.get(key);if(!tab){tab=new Map();patterns.set(key,tab);}const mi=m.toString(16);
  if(!tab.has(mi)){tab.set(mi,{w:Math.min(w,h),h:Math.max(w,h),m,T:norm});metrics.modules++;}
 }
 for(let k=1;k<=max;k++)record(k,k+1,bit(k),[[k,0,0,k,k+1]]);
 for(const piece of options.donors??[]){if(piece.T.some(t=>t[0]<1||t[0]>max))continue;record(piece.w,piece.h,mask(piece.T),piece.T);}
 for(const [k,T] of Object.entries(initial))add(T,null);
 for(let round=0;round<(options.rounds??8);round++){
  metrics.rounds++;const oldSize=states.length,oldModules=metrics.modules;
  for(const st of states.slice(0,oldSize)){if(st.r)continue;st.r=pieces(st.T);for(const r of st.r){
    const t=r.tiles.map(i=>st.T[i]).map(([k,x,y,w,h])=>[k,x-r.x,y-r.y,w,h]);record(r.w,r.h,mask(t),t);
  }}
  for(const st of states.slice(0,oldSize)){for(const r of st.r){metrics.sources++;const gone=r.tiles.map(i=>st.T[i]),before=mask(gone),outside=st.m^before,slot=new Set(r.tiles);
   for(const donor of patterns.get(shape(r.w,r.h)).values()){
    if(before===donor.m||(outside&donor.m)!==0n)continue;metrics.compatible++;const newMask=(outside|donor.m).toString(16);
    if((byMask.get(newMask)??0)>=(options.perMask??8))continue;
    for(const d of (options.reflect?[0,2,4,6]:[0])){
     const replaced=donor.T.map(([k,x,y,w,h])=>{if(donor.w!==r.w)[x,y,w,h]=[y,x,h,w];if(d&2)x=r.w-x-w;if(d&4)y=r.h-y-h;return [k,r.x+x,r.y+y,w,h];});
     metrics.positions++;const T=st.T.filter((_,i)=>!slot.has(i)).concat(replaced);add(T,{from:st.key,removed:gone,added:replaced,box:[r.x,r.y,r.w,r.h]});
    }
   }
  }}
  if(states.length===oldSize&&metrics.modules===oldModules)break;
 }
 const found={};for(const [m,v] of parents)if(!(m in initial)){
   const c=new Uint8Array(side*side);for(const [k,x,y,w,h] of v.T){if(x<0||y<0||x+w>side||y+h>side||w*h!==k*(k+1))throw Error("bounds");for(let y0=y;y0<y+h;y0++)for(let x0=x;x0<x+w;x0++)if(c[y0*side+x0]++)throw Error("overlap");}if(c.includes(0))throw Error("gap");found[m]=v;
 }
 return {distinct:byMask.size,geometries:states.length,moduleCount:metrics.modules,found,metrics};
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
 const dir=path.dirname(fileURLToPath(import.meta.url));
 const read=f=>fs.readFileSync(path.join(dir,f),"utf8");
 const first=JSON.parse(read("N48-55-positive-catalogue.json")).geometry;
 for(const q of JSON.parse(read("N48-two-new-first-boards.json")).new_boards)first[q.mask]=q.tiles;
 const dict=new Map();for(const line of read("donor-seeds.jsonl").trim().split(/\r?\n/))for(const p of gatherSmallRectangles(JSON.parse(line)[2])){
  const key=[Math.min(p.w,p.h),Math.max(p.w,p.h),p.T.map(t=>t[0]).sort((a,b)=>a-b).join(",")].join("|");if(!dict.has(key))dict.set(key,p);}
 const donors=[...dict.values()];const pre=moduleClosure(140,first,subrectangles,geometryKey,{perMask:6,rounds:15,reflect:true,donors});
 const expanded={...first};for(const [m,o] of Object.entries(pre.found))expanded[m]=o.T;
 const joins=joinRectangles(140,expanded,donors,subrectangles,210000);
 const result=moduleClosure(140,first,subrectangles,geometryKey,{perMask:10,rounds:20,reflect:true,donors:[...donors,...joins.donors]});
 console.log(JSON.stringify(result));
}
