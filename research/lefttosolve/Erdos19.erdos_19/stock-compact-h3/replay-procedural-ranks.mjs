import {createHash} from "node:crypto";
import {readFileSync} from "node:fs";
const pop=new Uint8Array(4096);for(let i=1;i<4096;i++)pop[i]=1+pop[i&(i-1)];
function lexs(a,b){const common=Math.min(a.length,b.length);for(let i=0;i<common;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length}
function score(order,width){const columns=Array(width).fill(0);for(let i=0;i<order.length;i++)for(let v=0;v<width;v++)if(order[i]&(1<<v))columns[v]|=1<<i;return columns.sort((a,b)=>a-b)}
function orbit(rows){
 const n=rows.length, support=rows.reduce((x,y)=>x|y,0),w=32-Math.clz32(support),inc=Array.from({length:w},(_,v)=>rows.flatMap((x,i)=>x&(1<<v)?[i]:[])),pts=rows.map(m=>Array.from({length:w},(_,v)=>v).filter(v=>m&(1<<v)));
 const rank=xs=>{const ordered=[...new Set(xs)].sort();return xs.map(x=>ordered.indexOf(x))};
 let rc=rows.map(()=>0),sc=inc.map(()=>0),prev=0;
 for(let fuel=0;fuel<25;fuel++){
  rc=rank(rc.map((r,i)=>r+':'+pts[i].map(v=>sc[v]).sort((a,b)=>a-b).join(',')));
  sc=rank(sc.map((r,v)=>r+':'+inc[v].map(i=>rc[i]).sort((a,b)=>a-b).join(',')));
  const count=new Set(rc).size+new Set(sc).size;if(count===prev)break;prev=count;
 }
 const groups=[...new Set(rc)].sort((a,b)=>a-b).map(c=>rows.filter((_,i)=>rc[i]===c));
 const orders=(arr)=>{if(!arr.length)return [[]];const [h,...t]=arr;return orders(t).flatMap(o=>Array.from({length:o.length+1},(_,i)=>[...o.slice(0,i),h,...o.slice(i)]))};
 let best,chosen;
 function choose(j,prefix){if(j===groups.length){const s=score(prefix,w);if(!best||lexs(s,best)<=0){best=s;chosen=prefix}return}for(const part of orders(groups[j]))choose(j+1,[...prefix,...part]);}
 choose(0,[]);if([...chosen].sort((a,b)=>a-b).join()!==[...rows].sort((a,b)=>a-b).join())throw Error('row permutation failed');
 const target=chosen.map((_,i)=>best.reduce((m,key,v)=>m|(((key>>>i)&1)<<v),0));
 if(Math.max(0,...rows)>=(1<<w))throw Error('model exceeds width');return target;
}
function expand(rows){
 const support=rows.reduce((a,b)=>a|b,0),w=32-Math.clz32(support),min=Math.max(3,...rows.map(m=>pop[m])),loss=rows.reduce((s,m)=>s+pop[m]*(pop[m]-1)/2-1,0),seen=new Set(),sites=[];
 for(let v=0;v<w;v++){let key=0;for(let i=0;i<rows.length;i++)if(rows[i]&(1<<v))key|=1<<i;if(!key||seen.has(key))continue;seen.add(key);sites.push([key,v])}
 const chosen=[[0,0,0]];for(const [key,v]of sites){const length=chosen.length;for(let i=0;i<length;i++){const [type,mask,size]=chosen[i];if(size<5&&!(key&type))chosen.push([type|key,mask|(1<<v),size+1]);}}
 const x=[];for(const [type,mask,old]of chosen)for(let n=Math.max(min,old);n<=5;n++){const fresh=n-old;if(w+fresh<=12&&loss+n*(n-1)/2-1<=23)x.push(mask|(((1<<fresh)-1)<<w))}return x;
}
function guess(p){
 if(p.length<6)return false;const loss=p.reduce((s,m)=>s+pop[m]*(pop[m]-1)/2-1,0),min=Math.max(3,...p.map(m=>pop[m])),cap=Math.min(11-p.length,Math.floor((23-loss)/(min*(min-1)/2-1))),k=5-cap;
 if(k<=0)return false;
 const sorted=[...p].sort((a,b)=>p.filter(m=>m!==b&&(m&b)).length-p.filter(m=>m!==a&&(m&a)).length);
 function assign(n,used,occupied){if(n===sorted.length)return true;const m=sorted[n];for(let c=0;c<Math.min(used+1,k);c++){const bit=BigInt(m)<<BigInt(12*c);if(!(occupied&bit)&&assign(n+1,Math.max(used,c+1),occupied|bit))return true}return false}
 return assign(0,0,0n);
}
function regular(rows){const support=rows.reduce((a,b)=>a|b,0);return new Set(rows).size===rows.length&&support<4096&&((support+1)&support)===0}
function advance(source){const all=[];let cut=0,edges=0;
 for(const p of source){if(!regular(p))throw Error('unpacked computed input');if(guess(p)){cut++;continue}for(const x of expand(p)){const candidate=orbit([x,...p]);if(!regular(candidate))throw Error('unpacked computed child');all.push(candidate);edges++}}
 all.sort(lexs);const rows=all.filter((r,i)=>!i||lexs(all[i-1],r)!==0);return {rows,cut,edges};
}
let rows=[[]];
const expected=JSON.parse(readFileSync(new URL("./procedural-ranks.json",import.meta.url)));
for(const record of expected){
  const next=advance(rows);rows=next.rows;
  const digest=createHash("sha256").update(rows.map(p=>p.join(" ")).join("\n")+"\n").digest("hex");
  if(next.cut!==record.cut||next.edges!==record.edges||rows.length!==record.models||digest!==record.sha256)throw Error("independent procedural rank mismatch "+record.rank);
  console.log(record.rank,rows.length,next.cut,next.edges,digest);
}
