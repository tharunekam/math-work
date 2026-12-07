import fs from "node:fs";
import path from "node:path";
import {fileURLToPath,pathToFileURL} from "node:url";

export function subrectangles(side,T){
 const xs=[...new Set(T.flatMap(t=>[t[1],t[1]+t[3]]))].sort((a,b)=>a-b),ys=[...new Set(T.flatMap(t=>[t[2],t[2]+t[4]]))].sort((a,b)=>a-b);
 const vertical=new Map(),horizontal=new Map();
 for(const x of xs){const h=new Uint8Array(side);for(const [,u,v,w,d] of T)if(u<x&&x<u+w)for(let q=v;q<v+d;q++)h[q]=1;const sums=new Uint16Array(side+1);for(let y=0;y<side;y++)sums[y+1]=sums[y]+h[y];vertical.set(x,sums);}
 for(const y of ys){const h=new Uint8Array(side);for(const [,u,v,w,d] of T)if(v<y&&y<v+d)for(let q=u;q<u+w;q++)h[q]=1;const sums=new Uint16Array(side+1);for(let x=0;x<side;x++)sums[x+1]=sums[x]+h[x];horizontal.set(y,sums);}
 const out=[];
 for(let a=0;a<xs.length;a++)for(let b=a+1;b<xs.length;b++){const x=xs[a],right=xs[b],vl=vertical.get(x),vr=vertical.get(right);
  const Y=ys.filter(y=>{const line=horizontal.get(y);return line[right]===line[x];});
  for(let c=0;c<Y.length;c++)for(let d=c+1;d<Y.length;d++){const y=Y[c],top=Y[d];if(vl[top]!==vl[y]||vr[top]!==vr[y])continue;
   const tiles=[];for(let i=0;i<T.length;i++){const t=T[i];if(x<=t[1]&&t[1]<right&&y<=t[2]&&t[2]<top)tiles.push(i);}
   if(tiles.length>1&&tiles.length<T.length)out.push({x,y,w:right-x,h:top-y,tiles});
  }
 }return out;
}
export function subrectangleMoves(side,T){
 const out=[];for(const r of subrectangles(side,T)){const slots=new Set(r.tiles);for(let d=1;d<8;d++){if((d&1)&&r.w!==r.h)continue;out.push(T.map((t,i)=>{if(!slots.has(i))return t;let [k,x,y,w,h]=t;x-=r.x;y-=r.y;
  if(d&1)[x,y,w,h]=[y,x,h,w];if(d&2)x=r.w-x-w;if(d&4)y=r.h-y-h;return [k,r.x+x,r.y+y,w,h];}));}}return out;
}
export function geometryKey(side,T){let best=null;for(let d=0;d<8;d++){const v=[];for(let [k,x,y,w,h] of T){if(d&1)[x,y,w,h]=[y,x,h,w];if(d&2)x=side-x-w;if(d&4)y=side-y-h;v.push(k,x,y,w);}
 const key=String.fromCharCode(...v);if(best===null||key<best)best=key;}return best;
}

export function moduleClosure(side,initial,cut,canonicalKey,options={}){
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
 const read=name=>JSON.parse(fs.readFileSync(path.join(dir,name),"utf8"));
 const initial=read("N48-55-positive-catalogue.json").geometry;
 for(const v of read("N48-two-new-first-boards.json").new_boards)initial[v.mask]=v.tiles;
 const result=moduleClosure(140,initial,subrectangles,geometryKey,{perMask:6,rounds:15,reflect:true});
 console.log(JSON.stringify(result));
}
