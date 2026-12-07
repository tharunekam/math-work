import fs from "node:fs";
import zlib from "node:zlib";
import crypto from "node:crypto";
import {pathToFileURL} from "node:url";
import {fourCornerSearch} from "./signed_four_corner_coordinates.mjs";

export function perimeterCases(side,K,E,solver,opt){
  const n=K.length, ids=m=>K.flatMap((k,j)=>m&(1<<j)?[j]:[]), ix=m=>31-Math.clz32(m),
    BL=ix(E[0][0]&E[2][0]),BR=ix(E[0][0]&E[3][0]),TL=ix(E[1][0]&E[2][0]),TR=ix(E[1][0]&E[3][0]);
  for(const [h,v] of [[0,2],[0,3],[1,2],[1,3]]){const q=E[h][0]&E[v][0];if(!q||q&(q-1)||!((E[h][1]^E[v][1])&q))throw Error("bad corners");}
  if((E[0][0]&E[1][0])||(E[2][0]&E[3][0]))throw Error("opposite faces meet");
  const ends=[[BL,BR],[TL,TR],[BL,TL],[BR,TR]],orders=E.map(([m,f],i)=>{
    const [a,b]=ends[i],mid=ids(m).filter(j=>j!==a&&j!==b),out=[];
    function visit(s,t){if(!t.length){out.push([a,...s,b]);return;}for(let z=0;z<t.length;z++)visit([...s,t[z]],t.filter((_,k)=>k!==z));}
    visit([],mid);return out;
  });
  const all=[],arr=[],stats={tuples:0,overlap:0,closed:0,limited:0,nodes:0},limited=[];let witness=null;
  function outer(i){
    if(witness)return;
    if(i<4){for(const row of orders[i]){arr.push(row);outer(i+1);arr.pop();if(witness)break;}return;}
    stats.tuples++;const pieces=new Map();
    for(let d=0;d<4;d++){let cursor=0;for(const j of arr[d]){
      const k=K[j],len=k+!!(E[d][1]&(1<<j)),depth=2*k+1-len;
      const tile=d<2?[k,cursor,d===0?0:side-depth,len,depth]:[k,d===2?0:side-depth,cursor,depth,len];
      if(pieces.has(j)){if(!pieces.get(j).every((n,i)=>n===tile[i]))throw Error("inconsistent corners");}
      else pieces.set(j,tile);cursor+=len;
    }if(cursor!==side)throw Error("bad length");}
    const fixed=[...pieces.values()];for(let i=0;i<fixed.length;i++)for(let j=0;j<i;j++){const a=fixed[i],b=fixed[j];if(a[1]<b[1]+b[3]&&b[1]<a[1]+a[3]&&a[2]<b[2]+b[4]&&b[2]<a[2]+a[4]){stats.overlap++;return;}}
    const r=solver(side,K,E.slice(0,2),E.slice(2),{seed:opt.seed,draws:1,cap:opt.cap,order:arr[0],bottomIndex:0,fixed,onlyBottomCorners:true,saveNear:false,largeFirst:true});
    stats.nodes+=r.stats.nodes;stats.closed+=r.stats.exhausted;stats.limited+=r.stats.limited;
    if(r.stats.limited)limited.push(arr.map(item=>item.slice()));
    if(r.witness)witness=r.witness;
  }
  if(opt.only){for(const args of opt.only){arr.push(...args);outer(4);arr.length=0;if(witness)break;}}else outer(0);return {stats,limited,witness};
}

export function nearbyEdges(H,V,E,threshold){
  function distance(a,b){let q=(a[0]^b[0])|(a[0]&b[0]&(a[1]^b[1])),c=0;for(;q;q&=q-1)c++;return c;}
  const rows=[H,H,V,V].map((v,d)=>v.map((e,i)=>[distance(e,E[d]),i,e]).filter(t=>t[0]<=threshold).sort((a,b)=>a[0]-b[0]));
  function corner(a,b){const q=a[0]&b[0];return q&&!(q&(q-1))&&((a[1]^b[1])&q);}
  const result=[];
  for(const [da,ia,a] of rows[0]){for(const [db,ib,b] of rows[1]){const hd=da+db;if(hd>threshold)break;if(a[0]&b[0])continue;
    for(const [dc,ic,c] of rows[2]){const hdc=hd+dc;if(hdc>threshold)break;if(!corner(a,c)||!corner(b,c))continue;
      for(const [dd,id,d] of rows[3]){const total=hdc+dd;if(total>threshold)break;if(c[0]&d[0]||!corner(a,d)||!corner(b,d))continue;
        result.push({total,delta:[da,db,dc,dd],ids:[ia,ib,ic,id]});
      }
    }
  }}
  result.sort((a,b)=>a.total-b.total);return result;
}
function decode(t){const b=zlib.gunzipSync(Buffer.from(t.base64_gzip,"base64"));if(crypto.createHash("sha256").update(b).digest("hex")!==t.sha256)throw Error("bad boundary table");return Array.from({length:t.count},(_,i)=>[b.readUInt32LE(16*i),b.readUInt32LE(16*i+8)]);}
if(process.argv[1]&&pathToFileURL(process.argv[1]).href===import.meta.url){
 const [tables,quartets,capRaw]=process.argv.slice(2),z=JSON.parse(fs.readFileSync(tables,"utf8")),q=JSON.parse(fs.readFileSync(quartets,"utf8")),h=decode(z.horizontal),v=decode(z.vertical);
 for(const [i,a] of q.cases.entries()){const [b,t,l,r]=a.rowIndices,E=[h[b],h[t],v[l],v[r]],o=perimeterCases(z.side,z.labels,E,fourCornerSearch,{seed:1,cap:Number(capRaw??60000)});console.log(JSON.stringify({i,stats:o.stats,witness:o.witness,limited:o.limited}));}
}
