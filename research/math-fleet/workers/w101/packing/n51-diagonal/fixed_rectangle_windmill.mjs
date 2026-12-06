import fs from "node:fs";
import path from "node:path";
import {fileURLToPath,pathToFileURL} from "node:url";
import {joinRectangles} from "./guillotine_rectangle_subassemblies.mjs";
import {subrectangles} from "./exchange_rectangular_subassemblies.mjs";

export function windmillTargets(pool,targets,initial,options={}){
 let stride=1;
 for(const b of pool)stride=Math.max(stride,b.w+1,b.h+1);
 for(const t of targets)stride=Math.max(stride,t.W+1,t.H+1);
 const states=pool.map(b=>({...b,mask:BigInt("0x"+b.m)})),undirected=new Map(),dims=new Map(),byW=new Map(),byH=new Map(),out=new Map();
 function append(dic,k,val){let a=dic.get(k);if(!a)dic.set(k,a=[]);a.push(val);}
 for(let id=0;id<states.length;id++){const p=states[id];for(const [w,h] of p.w===p.h?[[p.w,p.h]]:[[p.w,p.h],[p.h,p.w]]){
   let key=w*stride+h,arr=dims.get(key);if(!arr){dims.set(key,arr=[]);append(byW,w,[w,h]);append(byH,h,[w,h]);}arr.push(id);}}
 const dominoes=options.tileKind==="domino";
 if(options.tileKind!=null&&!["domino","oblong"].includes(options.tileKind))throw Error("unsupported tile type");
 const correctShape=(k,w,h)=>Math.min(w,h)===k&&Math.max(w,h)===(dominoes?2*k:k+1);
 const lim=options.cap??10000000;let joins=0,shapes=0,answers=0,limited=false;
 function layout(i){const p=states[i];let T;if(p.T)T=p.T;else{const [a,b,w,d]=p.parts;T=[];for(const [j,offset] of [[a,0],[b,d]])for(let [k,x,y,c,h] of layout(j)){if(states[j].w!==w)[x,y,c,h]=[y,x,h,c];T.push([k,x,y+offset,c,h]);}}
  return p.transposed?T.map(([k,x,y,w,h])=>[k,y,x,h,w]):T;}
 for(const target of targets){
  const {W,H,allow}=target;const allowed=allow.map(m=>BigInt("0x"+m));let local=0;
  const subsetCache=new Map(),isAllowed=m=>{if(allowed.length===1)return !(m&~allowed[0]);let h=subsetCache.get(m);if(h===undefined){h=allowed.some(a=>!(m&~a));if(subsetCache.size<200000)subsetCache.set(m,h);}return h;};
  for(const [wk,topList] of dims){let aw=Math.floor(wk/stride),t=wk%stride,left=H-t,wr=W-aw;if(left<2||wr<1)continue;
   for(const [cw,lh] of byH.get(left)??[]){let gap=aw-cw;if(gap<1)continue;
    for(const [g,q] of byW.get(gap)??[]){let bh=left-q;if(bh<=0)continue;
     const part=[[wk,aw,0,left],[wr*stride+t+q,wr,aw,bh],[(W-cw)*stride+bh,W-cw,cw,0],[cw*stride+left,cw,0,0],[gap*stride+q,gap,cw,bh]];
     let row=part.map(p=>dims.get(p[0]));if(row.some(a=>!a))continue;shapes++;
     const ind=[0,1,2,3,4].sort((a,b)=>row[a].length-row[b].length),sel=[];
     function join(depth,used){
      if(limited)return;if(depth===5){const tag=W+"/"+H+"/"+used.toString(16);if(out.has(tag))return;const T=[];for(let k=0;k<5;k++){let i=sel[k],[hash,w,x,y]=part[k];for(let [j,u,v,c,d] of layout(i)){if(states[i].w!==w)[u,v,c,d]=[v,u,d,c];T.push([j,x+u,y+v,c,d]);}}
       let a=T.reduce((v,t)=>v+t[3]*t[4],0);if(a!==W*H||new Set(T.map(t=>t[0])).size!==T.length)throw Error("wrong area");for(let i=0;i<T.length;i++){let [k,x,y,w,h]=T[i];if(x<0||y<0||x+w>W||y+h>H||!correctShape(k,w,h))throw Error("bounds");for(let j=0;j<i;j++){let [,u,v,c,d]=T[j];if(x<u+c&&u<x+w&&y<v+d&&v<y+h)throw Error("overlap");}}
       out.set(tag,{w:W,h:H,T,mask:used.toString(16)});answers++;return;}
      const j=ind[depth];for(const id of row[j]){if(++joins>lim){limited=true;return;}const m=states[id].mask;if(used&m)continue;const next=used|m;if(!isAllowed(next))continue;sel[j]=id;join(depth+1,next);if(limited)return;}
     }
     join(0,0n);if(limited)break;
    }if(limited)break;
   }if(limited)break;
  }if(limited)break;
 }
 return {joins,shapes,answers,limited,modules:[...out.values()]};
}

if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
 const dir=path.dirname(fileURLToPath(import.meta.url)),read=f=>JSON.parse(fs.readFileSync(path.join(dir,f),"utf8"));
 const initial=read("N48-55-positive-catalogue.json").geometry;
 for(const v of read("N48-two-new-first-boards.json").new_boards)initial[v.mask]=v.tiles;
 for(const [m,v] of Object.entries(read("N48-six-rectangular-exchange-squares.json").result.sources))initial[m]=v.T;
 for(const [m,v] of Object.entries(read("N48-ten-more-rectangular-exchange-squares.json").replacements))initial[m]=v.T;
 const pool=joinRectangles(140,initial,read("N48-windmill-seed-modules.json").modules,subrectangles,250000,true);
 if(!pool.closed)throw Error("incomplete initial closure");
 const out=windmillTargets(pool.pool,[{W:140,H:140,allow:["ffffffffffff"]}],initial,{cap:100000000});
 console.log(JSON.stringify({states:pool.states,joinPairs:pool.joins,...out}));
}
