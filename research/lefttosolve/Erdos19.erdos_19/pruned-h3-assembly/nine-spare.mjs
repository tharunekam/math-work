import {createHash} from "node:crypto";
import {readFileSync,writeFileSync} from "node:fs";
import {allOldColors,availableFuture} from "../survivor-subtree-pruning/completion-palette.mjs";

const PRIOR=Array.from({length:48},(_,n)=>Array.from({length:12},(_,i)=>([1,7,5,11][n%4]*i+Math.floor(n/4))%12));const POPCNT=new Uint8Array(4096);for(let i=1;i<4096;i++)POPCNT[i]=1+POPCNT[i&(i-1)];
function directPhysicalWord(p){
 const rows=[...p].sort((a,b)=>a-b);
 for(let i=0;i<12;i++)for(let j=0;j<i;j++){const pair=(1<<i)|(1<<j);if(!p.some(m=>(m&pair)===pair))rows.push(pair)}
 const priorities=PRIOR;
 const n=rows.length;
 for(let pass=0;pass<priorities.length;pass++){const occ=new Int8Array(n);occ.fill(-1);const dom=new Uint16Array(n),sizes=new Uint8Array(n);
 for(let i=0;i<n;i++){dom[i]=4095^rows[i];sizes[i]=POPCNT[dom[i]]}
 let failed=false;
 for(let step=0;step<n;step++){
  let pick=-1,minimum=20;for(let j=0;j<n;j++)if(occ[j]<0 && sizes[j]<minimum){pick=j;minimum=sizes[j]}
  if(minimum===0){failed=true;break}
  const color=priorities[pass].find(c=>dom[pick]&(1<<c)),bit=1<<color;occ[pick]=color;
  for(let j=0;j<n;j++)if(occ[j]<0&&(rows[j]&rows[pick])&&(dom[j]&bit)){dom[j]^=bit;sizes[j]--}
 }
 if(failed)continue;
 const used=Array.from({length:12},(_,i)=>4096|(1<<i));
 for(let j=0;j<n;j++){const c=occ[j];if(c<0||c>=12||(used[c]&rows[j]))throw Error("bad direct greedy coloring");used[c]|=rows[j];}
 const byMask=new Map(rows.map((m,i)=>[m,occ[i]]));
 const raw=[...p,...rows.slice(p.length),...Array.from({length:12},(_,i)=>4096+(1<<i))];
 const labels=raw.map(m=>(m&4096)?31-Math.clz32(m&4095):byMask.get(m));
 const word=labels.reduceRight((a,c)=>16n*a+BigInt(c),0n);
 let test=word;const occupied=Array(12).fill(0);for(const m of raw){const c=Number(test%16n);test/=16n;if(c>=12||(occupied[c]&m))throw Error("raw palette conflict");occupied[c]|=m}
 if(test!==0n)throw Error("extra digits");return [pass,word.toString(),raw.length];
 }
 return null;
}

const [input,output,replayAll]=process.argv.slice(2);
const models=JSON.parse(readFileSync(input)).models;
const sha=s=>createHash("sha256").update(s).digest("hex");
if(sha(models.map(p=>p.join(" ")).join("\n")+"\n")!=="41dc06e735d1cc715712777f9a6bba819b89d6db4901d52b3994c9ea6608f20d")
  throw Error("unexpected filtered ninth row order");
if(replayAll!==undefined&&replayAll!=="--all")throw Error("usage: node nine-spare.mjs RANK9.json OUTPUT [--all]");
const tape=[],active=[],counts=Array(48).fill(0),all=Array(48).fill(0);
let assignments=0,totalAssignments=0;
for(const [index,p]of models.entries()){
  const {limit}=availableFuture(p);let cut;
  allOldColors(p,(colors,k)=>{
    if(k+limit>5)return false;
    cut=[k,colors.reduce((s,c,i)=>s+c*8**i,0)];return true;
  });
  const word=(!cut||replayAll)?directPhysicalWord(p):null;
  if(!cut||replayAll){if(!word)throw Error("no twelve-coloring at "+index);all[word[0]]++;totalAssignments+=word[2]}
  if(cut)tape.push(cut);
  else {const [pass,code,length]=word;counts[pass]++;assignments+=length;tape.push([code]);active.push([index,code]);}
}
const summary=JSON.parse(readFileSync(new URL("./nine-spare-summary.json",import.meta.url)));
if(active.length!==summary.active||assignments!==summary.activeLength||sha(JSON.stringify(active))!==summary.activeWordHash||
   JSON.stringify(counts)!==JSON.stringify(summary.activeByPriority))throw Error("active ninth-row commitments differ");
if(replayAll&&(totalAssignments!==summary.fullLength||JSON.stringify(all)!==JSON.stringify(summary.fullByPriority)))
  throw Error("full ninth-row coloring commitments differ");
writeFileSync(output,JSON.stringify(tape)+"\n");
console.log(JSON.stringify({models:models.length,cut:models.length-active.length,active:active.length,
  assignments,activeWordHash:summary.activeWordHash,totalChecked:all.reduce((a,b)=>a+b,0),totalAssignments}));
