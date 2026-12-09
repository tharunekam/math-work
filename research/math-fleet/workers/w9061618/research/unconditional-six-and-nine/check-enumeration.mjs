import {createHash} from "node:crypto";
import {readFileSync,writeFileSync} from "node:fs";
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
function regular(rows){const support=rows.reduce((a,b)=>a|b,0);return new Set(rows).size===rows.length&&support<4096&&((support+1)&support)===0}
const [packet,output]=process.argv.slice(2);
const manifest=JSON.parse(readFileSync(packet+'/manifest.json','utf8'));
const sha=bytes=>createHash('sha256').update(bytes).digest('hex');
function original(n){
 const info=manifest[n];
 const raw=Buffer.concat(info.parts.map(p=>{
   const b=readFileSync(packet+'/'+p.name);
   if(sha(b)!==p.sha256)throw Error('source part checksum');
   return b;
 }));
 if(sha(raw)!==info.sha256)throw Error('packed bank checksum');
 const rows=[];
 for(let i=0;i<info.original.models;i++){
   const family=[];
   for(let j=0;j<n;j++){const b=12*j;family.push((raw.readUInt16LE(i*info.width+(b>>3))>>(b&7))&4095);}
   rows.push(family);
 }
 return rows;
}
const stages=[];
let prev=[[]];
for(let n=1;n<=9;n++){
 let edges=0,next;
 if(n<=5){
   const seen=new Map();
   for(const old of prev){if(!regular(old))throw Error('prior packing');
     for(const x of expand(old)){const child=orbit([x,...old]);edges++;if(!regular(child))throw Error('child packing');
       seen.set(child.join(','),child);}}
   next=[...seen.values()];
 }else{
   next=original(n);
   if(!next.every(regular))throw Error('non-packed original geometry');
   const index=new Map(next.map((g,i)=>[g.join(','),i])),reached=new Uint8Array(next.length);
   if(index.size!==next.length)throw Error('duplicate original geometry');
   for(const old of prev)for(const x of expand(old)){
     const child=orbit([x,...old]);edges++;const id=index.get(child.join(','));
     if(id===undefined)throw Error('unrecognized extension in rank '+n);
     reached[id]=1;
   }
   if(reached.some(v=>!v))throw Error('missing original representative in rank '+n);
 }
 next.sort(lexs);
 const stage={rank:n,edges,models:next.length,regular:next.every(regular),
   lean_order_sha256:sha(next.map(g=>g.join(' ')).join('\n')+'\n')};
 if(!stage.regular)throw Error('non-packed geometric input');
 stages.push(stage);prev=next;console.log(JSON.stringify(stage));
}
writeFileSync(output,JSON.stringify(stages,null,2)+'\n');
