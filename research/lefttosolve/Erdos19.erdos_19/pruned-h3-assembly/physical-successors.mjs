import {createHash} from "node:crypto";
import {mkdirSync,readFileSync,writeFileSync} from "node:fs";
import {gzipSync} from "node:zlib";
import {join} from "node:path";
import {allOldColors,availableFuture} from "../survivor-subtree-pruning/completion-palette.mjs";

const POPCNT=new Uint8Array(4096);for(let i=1;i<4096;i++)POPCNT[i]=1+POPCNT[i&(i-1)];
function directPhysicalWord(p){
 const rows=[...p].sort((a,b)=>a-b);
 for(let i=0;i<12;i++)for(let j=0;j<i;j++){const pair=(1<<i)|(1<<j);if(!p.some(m=>(m&pair)===pair))rows.push(pair)}
 const priorities=[[1,0],[7,0],[5,0],[11,0],[1,1],[5,2]].map(([m,b])=>Array.from({length:12},(_,i)=>(m*i+b)%12));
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
 throw Error("out of six priorities for physical masks "+p);
}
function directTail(p,engine,allOldColors,counts,assignments,rare) {
  const support=p.reduce((a,b)=>a|b,0);
  const paintings=[];
  allOldColors(p,(colors)=>{
    let used=[0,0,0,0,0],code=0;
    for(let i=0;i<p.length;i++){used[colors[i]]|=p[i];code+=colors[i]*8**i;}
    paintings.push({used,code});return false;
  });
  const cache=new Map();
  function allowances(mask){
    if(cache.has(mask))return cache.get(mask);
    const allowed=paintings.map(({used})=>used.reduce((m,occupied,c)=>m|((mask&occupied)?0:1<<c),0));
    cache.set(mask,allowed);return allowed;
  }
  const firstBit=m=>31-Math.clz32(m&-m);
  function outcome(x,y){
    const pair=y!==undefined;
    if((support|x|(y||0))!==4095)return [-1];
    const a=allowances(x),b=pair?allowances(y):null;
    for(let i=0;i<paintings.length;i++){
      if(!a[i]||(pair&&!b[i]))continue;
      if(!pair)return [firstBit(a[i])+8*paintings[i].code];
      let choices=a[i];
      while(choices){
        const bit=choices&-choices;choices^=bit;
        const partner=(x&y)?(b[i]&~bit):b[i];
        if(partner)return [firstBit(partner)+8*firstBit(bit)+64*paintings[i].code];
      }
    }
    const rows=pair?[y,x,...p]:[x,...p];
    const [pass,word,length]=directPhysicalWord(rows);
    const rank=rows.length-10;
    counts[rank][pass]++;
    assignments[rank]+=length;
    if(pass>=4)rare.push([rows,pass,word]);
    return [-3,word];

  }
  const first=[];
  for(const extended of engine.extensions(p)){
    const x=extended.at(-1),second=[];
    for(const completed of engine.extensions([x,...p])){
      const y=completed.at(-1);second.push([y,outcome(x,y)]);
    }
    first.push([x,outcome(x),second]);
  }
  return first;
}

const [original,rankNine,output,chunkText,emitFlag]=process.argv.slice(2);
if(!original||!rankNine||!output||!/^\d+$/.test(chunkText)||![undefined,"--emit"].includes(emitFlag))
  throw Error("usage: node physical-successors.mjs ORIGINAL RANK9.json OUT CHUNK [--emit]");
const sha=s=>createHash("sha256").update(s).digest("hex");
const src=readFileSync(original);
if(createHash("sha1").update("blob "+src.length+"\0").update(src).digest("hex")!=="142afa1a4321b48c4c8416ea3bedc087cf9ecc78")
  throw Error("unexpected original extension source");
const prefix=src.toString("utf8").split("function refinementRanks(")[0].replace(/^import.*$/gm,"");
const engine={extensions:new Function(prefix+"\nreturn extensions;")()};
const models=JSON.parse(readFileSync(rankNine)).models;
if(sha(models.map(p=>p.join(" ")).join("\n")+"\n")!=="41dc06e735d1cc715712777f9a6bba819b89d6db4901d52b3994c9ea6608f20d")
  throw Error("unexpected ninth geometry");
const active=[];
for(const [i,p]of models.entries()){
  const {limit}=availableFuture(p);
  if(!allOldColors(p,(_,k)=>k+limit<=5))active.push([i,p]);
}
if(active.length!==27558)throw Error("unexpected ordinary survivors");
const chunk=Number(chunkText),slice=active.slice(chunk*1000,chunk*1000+1000);
if(!slice.length)throw Error("empty chunk");
const counts=[Array(6).fill(0),Array(6).fill(0)],assignments=[0,0],rare=[],parents=[];
mkdirSync(output,{recursive:true});
for(const [index,p]of slice){
  const tape=directTail(p,engine,allOldColors,counts,assignments,rare);
  parents.push([index,sha(JSON.stringify(tape))]);
  if(emitFlag)writeFileSync(join(output,"physical-"+index+".json.gz"),gzipSync(JSON.stringify({variant:"Physical",index,p,tape,archive:[]})));
}
const expected=JSON.parse(readFileSync(new URL("./physical-successors-summary.json",import.meta.url))).blocks[chunk];
if(JSON.stringify(counts)!==JSON.stringify(expected.counts)||JSON.stringify(assignments)!==JSON.stringify(expected.physicalAssignments)||
   sha(JSON.stringify(parents))!==expected.orderedWitnessDigestsSHA256)throw Error("direct terminal witness commitment failed");
writeFileSync(join(output,"physical-chunk-"+chunk+".json"),JSON.stringify({chunk,counts,assignments,parents,rare})+"\n");
console.log(JSON.stringify({chunk,parents:parents.length,counts,assignments,rare:rare.length}));
