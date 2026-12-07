/** Work out which forbidden partial patterns suffice for the triangle and three independent edges. */
import fs from 'node:fs';
import crypto from 'node:crypto';
import {denseNine,fourColourSix} from './check_dense_nine.mjs';
function projectionObstructions(inventory){
 const pairs=[];
 for(let a=0;a<6;a++) for(let b=a+1;b<6;b++) pairs.push([a,b]);
 const pairsIndex=(a,b)=>pairs.findIndex(([u,v])=>u===Math.min(a,b)&&v===Math.max(a,b));
 const perms=[];
 function visit(order){
   if(order.length===6){perms.push(order);return;}
   for(let a=0;a<6;a++) if(!order.includes(a)) visit([...order,a]);
 }
 visit([]);
 const swaps=perms.map(p=>pairs.map(([a,b])=>pairsIndex(p[a],p[b])));
 const maps=new Map, rows=new Map;
 function shape(mask){
   if(maps.has(mask))return maps.get(mask);
   let least=32768, good=[];
   const slots=pairs.map((_,i)=>i).filter(i=>mask>>i&1);
   for(const action of swaps){
     let out=0;
     for(let i=0;i<15;i++) if(mask>>action[i]&1)out|=1<<i;
     if(out>least)continue;
     if(out<least){good=[];least=out;}
     good.push(action.filter((_,i)=>out>>i&1).map(x=>slots.indexOf(x)));
   }
   const hit={least,good,width:slots.length};maps.set(mask,hit);return hit;
 }
 for(const [key] of [...inventory.projectorCuts,...inventory.fullCuts.map(([k,n])=>['32767:'+k,n])]){
   let [mask,value]=key.split(':').map(Number);
   const {least,good,width}=shape(mask);
   const digits=Array(width);
   for(let i=width-1;i>=0;i--){digits[i]=value&3;value>>>=2;}
   let best=Infinity;
   for(const order of good){
     const hues=new Int8Array(4).fill(-1);let k=0,res=0;
     for(const i of order){const c=digits[i];if(hues[c]<0)hues[c]=k++;res=4*res+hues[c];}
     if(res<best)best=res;
   }
   if(!rows.has(least))rows.set(least,new Set);
   rows.get(least).add(best);
 }
 return Object.fromEntries([...rows.entries()].sort((a,b)=>a[0]-b[0]).map(([m,rs])=>[m,[...rs].sort((a,b)=>a-b)]));
}

function minimizeForbidden(candidates, allowed) {
  const pairs=[];
  for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)pairs.push([a,b]);
  const idx=(a,b)=>pairs.findIndex(([u,v])=>u===Math.min(a,b)&&v===Math.max(a,b));
  const acts=[];
  function chart(order){if(order.length===6){acts.push(pairs.map(([a,b])=>idx(order[a],order[b])));return;}
    for(let a=0;a<6;a++)if(!order.includes(a))chart([...order,a]);
  }
  chart([]);
  const lookup=new Map, masks=new Map;
  function canonicalMask(mask){
    if(masks.has(mask))return masks.get(mask);
    let least=32768,chosen=[],orders=[];
    for(const act of acts){let target=0;
      for(let k=0;k<15;k++)if(mask>>act[k]&1)target|=1<<k;
      if(target>least)continue;
      if(target<least){least=target;orders=[];}
      const ix=act.filter((_,i)=>target>>i&1);orders.push(ix);
    }
    chosen=orders[0];
    const shape={least,chosen,orders};masks.set(mask,shape);return shape;
  }
  const table=[...allowed].map(code=>Array.from({length:15},(_,i)=>(code>>>(2*(14-i)))&3));
  function normalized(row,positions){
    let seen=0x7777,next=0,code=0;
    for(const i of positions){const c=row[i];let v=seen>>>(4*c)&15;
      if(v===7){v=next++;seen=seen&~(15<<(4*c))|v<<(4*c);}
      code=4*code+v;
    }
    return code;
  }
  function feasible(mask,row){
    const {least,chosen}=canonicalMask(mask);
    if(!lookup.has(least)){
      const ix=pairs.map((_,i)=>i).filter(i=>least>>i&1), data=new Set;
      for(const r of table)data.add(normalized(r,ix));
      lookup.set(least,data);
    }
    return lookup.get(least).has(normalized(row,chosen));
  }
  const minimal=new Map, hits={}, lifting=[];
  for(const [mask0,patterns] of Object.entries(candidates))for(const pattern of patterns){
    let mask=+mask0, bits=pattern;
    const row=new Int8Array(15).fill(-1);
    for(let i=14;i>=0;i--)if(mask>>i&1){row[i]=bits&3;bits>>>=2;}
    if(feasible(mask,row))throw Error('input is physically retained');
    for(let i=14;i>=0;i--){if(!(mask>>i&1))continue;const next=mask^(1<<i);if(!feasible(next,row))mask=next;}
    const {least,orders}=canonicalMask(mask);
    let best=Infinity,order=null;
    for(const act of orders){let word=normalized(row,act);if(word<best){best=word;order=act;}}
    const key=least+':'+best;
    if(!minimal.has(least))minimal.set(least,new Set);
    minimal.get(least).add(best);hits[key]=(hits[key]??0)+1;
    lifting.push([+mask0,pattern,mask,least,best]);
  }
  return {bank:Object.fromEntries([...minimal.entries()].sort((a,b)=>a[0]-b[0]).map(([k,v])=>[k,[...v].sort((a,b)=>a-b)])),
    lifts:lifting,hits,masksTested:masks.size,shapesTested:lookup.size,rowsTested:table.length};
}

const [src,out] = process.argv.slice(2);
const raw=fs.readFileSync(src);
const sha256=t=>crypto.createHash('sha256').update(t).digest('hex');
if(sha256(raw)!=='896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e')throw Error('catalogue mismatch');
const roots=raw.toString().trim().split(/\r?\n/).map(l=>{
  const [id,flag,n,w]=l.split(' ');
  return {id:Number(id),flag,n:Number(n),w};
}).filter(x=>x.flag==='K');
const ordinary=roots.filter(m=>4<=m.n&&m.n<=7&&!m.w.includes('3'));
const bank=fourColourSix(roots.filter(m=>m.n===6));
const cuts=new Map;
const record=(mask,code)=>{const key=mask+':'+code;cuts.set(key,(cuts.get(key)??0)+1);};
const triangle={k:6,edge:[[0,1],[2,3],[4,5],[6,7],[6,8],[7,8]]};
const proof=denseNine(ordinary,[triangle],0,1,bank,0,record);
if(proof.result[0].solutions!==0||proof.result[0].visits!==257569)throw Error('incomplete search');
const inventory={projectorCuts:[...cuts].filter(([k])=>!k.startsWith('32767:')),
  fullCuts:[...cuts].filter(([k])=>k.startsWith('32767:')).map(([k,v])=>[Number(k.split(':')[1]),v])};
const candidates=projectionObstructions(inventory);
const minimized=minimizeForbidden(candidates,bank);
const evidence={primary_sha256:sha256(raw),search:proof.result[0],raw_partial_probes:inventory.projectorCuts.length,
  raw_full_probes:inventory.fullCuts.length,distinct_canonical_probes:minimized.lifts.length,
  minimized_obstructions:Object.values(minimized.bank).reduce((a,ws)=>a+ws.length,0),
  smallest_masks:Object.keys(minimized.bank).length,bank:minimized.bank};
if(evidence.raw_partial_probes!==71142||evidence.minimized_obstructions!==1928)throw Error('unexpected obstruction audit');
fs.mkdirSync(out,{recursive:true});
for(const [fileName,data] of Object.entries({'minimized-obstructions.json':evidence,'minimization-lifts.json':minimized.lifts})){
  const content=JSON.stringify(data)+'\n';
  fs.writeFileSync(out+'/'+fileName,content);
  console.log(sha256(content),fileName);
}
