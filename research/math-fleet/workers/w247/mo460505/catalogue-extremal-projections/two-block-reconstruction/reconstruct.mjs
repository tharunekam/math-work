import assert from 'node:assert/strict';
import fs from 'node:fs';
import {published} from '../edge-fibres/skeleton.mjs';

function blockActions(blocks,gens){
 const key=row=>[...row].sort((a,b)=>a-b).join(','),idx=new Map(blocks.map((b,i)=>[key(b),i])),pairs=new Set;
 for(const b of blocks)for(let i=0;i<6;i++)for(let j=0;j<i;j++){const p=key([b[i],b[j]]);if(pairs.has(p))throw Error('duplicate pair');pairs.add(p);}
 if(idx.size!==143||pairs.size!==2145)throw Error('invalid input');
 const maps=gens.map(g=>blocks.map(b=>idx.get(key(b.map(x=>g[x])))));
 if(maps.some(g=>g.includes(undefined)||new Set(g).size!==143))throw Error('invalid generator');
 const group=[blocks.map((_,i)=>i)],seen=new Set([group[0].join(',')]);
 for(let i=0;i<group.length;i++)for(const g of maps){const a=group[i].map(x=>g[x]),k=a.join(',');if(!seen.has(k)){seen.add(k);group.push(a);}}
 return group;
}

function holeWindow(blocks,ids,additional=[]){
 const hole=[...new Set(ids.flatMap(i=>blocks[i]).concat(additional))].sort((a,b)=>a-b),H=new Set(hole),outside=Array.from({length:66},(_,i)=>i).filter(x=>!H.has(x)),rows=[],empty=[];
 const through=Array.from({length:66},()=>[]);
 for(const [id,b] of blocks.entries()){
  const ext=b.filter(x=>!H.has(x)),marks=b.filter(x=>H.has(x));if(!ext.length){empty.push(id);continue;}if(!marks.length)continue;
  const bits=[0,0,0];for(const p of ext){bits[p>>>5]|=1<<(p&31);through[p].push(rows.length);}rows.push({id,ext,marks,bits});
 }
 return {hole,outside,rows,through,empty};
}

function pencils(w,lo,hi){
 const {rows,outside,through}=w,min=Math.min(...rows.map(r=>r.ext.length)),max=Math.max(...rows.map(r=>r.ext.length)),selected=[],answer=[];let nodes=0;
 function visit(x,y,z,left){
  nodes++;const low=Math.max(0,lo-selected.length),high=hi-selected.length;
  if(left<low*min||left>high*max)return;
  if(left===0){answer.push([...selected].sort((a,b)=>a-b));return;}
  let best=-1,count=15,options=0;
  for(const p of outside){
   const bits=p<32?x:p<64?y:z;if(bits&(1<<(p&31)))continue;
   let n=0,opt=0;for(const [i,j] of through[p].entries()){
    const {ext,bits:[a,b,c]}=rows[j],rest=left-ext.length;
    if((a&x)||(b&y)||(c&z)||rest<Math.max(0,low-1)*min||rest>(high-1)*max)continue;
    opt|=1<<i;if(++n===count)break;
   }
   if(n===0)return;if(n<count){best=p;count=n;options=opt;}
  }
  if(best<0)return;
  while(options){const bit=options&-options;options^=bit;const id=through[best][31-Math.clz32(bit)],r=rows[id];
   selected.push(id);visit(x|r.bits[0],y|r.bits[1],z|r.bits[2],left-r.ext.length);selected.pop();}
 }
 visit(0,0,0,outside.length);return {answer,nodes};
}

function reconstructTwo(w){
 const meeting=w.hole.length===11,side=meeting?5:6,S=pencils(w,12,12).answer,aux=pencils(w,meeting?11:13,meeting?11:13).answer;
 if(!meeting&&aux.length)throw Error('possible changed empty-block intersection requires analysis');
 const pencilsAll=S.concat(meeting?aux:[]),m=pencilsAll.map(p=>p.reduce((a,i)=>a|1n<<BigInt(i),0n));
 const shared=w.rows.reduce((s,r,i)=>r.ext.length===4?s|1n<<BigInt(i):s,0n),all=(1n<<BigInt(w.rows.length))-1n;
 const src=new Set(w.hole.map(p=>w.rows.flatMap((r,i)=>r.marks.includes(p)?[i]:[]).join(',')));
 const groups=[];function collect(pos,used,chosen){if(chosen.length===side){if((used&shared)!==shared)throw Error('incomplete shared rows');groups.push({used,chosen});return;}
  for(let i=pos;i<S.length;i++)if(!(used&m[i]))collect(i+1,used|m[i],[...chosen,i]);}
 collect(0,0n,[]);let total=0,original=0;
 for(const h of meeting?aux.map((_,i)=>S.length+i):[-1])for(let i=0;i<groups.length;i++)for(let j=0;j<i;j++){
  const A=groups[i],B=groups[j],fixed=h<0?0n:m[h];
  if(((A.used|B.used)&fixed)||(A.used|B.used|fixed)!==all||(A.used&B.used)!==shared)continue;
  const valid=A.chosen.every(x=>B.chosen.every(y=>{const t=m[x]&m[y];return t&&!(t&(t-1n));}));if(!valid)continue;
  total++;if(A.chosen.concat(B.chosen,h<0?[]:[h]).every(k=>src.has(pencilsAll[k].join(','))))original++;
 }
 if(total!==1||original!==1)throw Error('another completion');
 return [meeting?'meeting':'disjoint',S.length,aux.length,groups.length].join('/');
}

function reconstructionCensus(B,G){
 const group=blockActions(B,G),hist={};for(let i=0;i<143;i++)for(let j=0;j<i;j++){
  if(group.some(g=>143*Math.max(g[i],g[j])+Math.min(g[i],g[j])<143*i+j))continue;
  const key=reconstructTwo(holeWindow(B,[i,j]));hist[key]=(hist[key]||0)+1;
 }return {order:group.length,hist};
}

export {blockActions,holeWindow,pencils,reconstructTwo,reconstructionCensus};
if(import.meta.url===new URL(process.argv[1],'file:').href){
 const load=p=>fs.readFileSync(new URL(p,import.meta.url),'utf8');
 const rows=load('../small-trade-distance/catalogues.txt').trim().split(/\r?\n/).map(s=>s.trim().split(/\s+/).map(x=>Number(x)-1));
 const gens=JSON.parse(load('../small-trade-distance/generators.json')).map(gs=>gs.map(g=>g.slice(1).map(x=>x-1)));
 const fourth=published(),inputs=[rows.slice(0,143),rows.slice(143,286),rows.slice(286),fourth.blocks];gens.push(fourth.grp);
 const result=inputs.map((B,i)=>reconstructionCensus(B,gens[i]));assert.deepEqual(result,JSON.parse(load('receipt.json')));
 console.log(JSON.stringify(result,null,2));
}
