/** Build or independently replay one physical geometric range. No dashboard or network calls. */
import {createHash} from "node:crypto";
import {readFileSync, writeFileSync} from "node:fs";
const local=p=>new URL(p,import.meta.url);
const raw=readFileSync(local("../../../census/population22.u64le"));
if(createHash("sha256").update(raw).digest("hex")!=="cf25d3078d127dd9d089da067b4fa8ea7e65aacd9eed8bb18eb7717f230101f0")
  throw Error("Unexpected original numeric catalogue");
const ranges=JSON.parse(readFileSync(local("../../../forest/full22-plan.json"),"utf8")).parts;
const [operation,rangeName,path]=process.argv.slice(2),range=Number(rangeName);
if(!["build","check"].includes(operation)||!Number.isInteger(range)||range<0||range>=24||!path)
  throw Error("Usage: node compact-forest.mjs build|check NUMERIC_RANGE FILE");
const words=[];for(let i=ranges[range].first;i<ranges[range].stop;i++)words.push(Number(raw.readBigUInt64LE(8*i)));
function stockCap20() {
 const bank=new Uint8Array(1<<20);
 for(let word=1;word<bank.length;word++) {
  let free=true;for(let d=1;3*d<20;d++)if(word&(word>>>d)&(word>>>(2*d))&(word>>>(3*d))){free=false;break;}
  if(free)bank[word]=bank[word&(word-1)]+1;
 }
 for(let bit=1;bit<bank.length;bit*=2)for(let start=0;start<bank.length;start+=2*bit)
   for(let j=start+bit;j<start+2*bit;j++)if(bank[j-bit]>bank[j])bank[j]=bank[j-bit];
 return bank;
}



function allCrossings() {
 const rows=[];
 for(let d=1;3*d<90;d++)for(let a=0;a+3*d<90;a++){
  if(a+3*d<67||a>=67)continue;
  let lo=0,hi=0,near=0,far=0,farCount=0;
  for(let k=0;k<4;k++){const i=a+k*d;if(i<32)lo|=1<<i;else if(i<45)hi|=1<<(i-32);else if(i<67)near|=1<<(i-45);else{far|=1<<(i-67);farCount++;}}
  rows.push({lo,hi,near,far,farCount,a,d});
 }
 return rows;
}

function forest(words, opts={}) {
 const cap=stockCap20(),nearWidth=22,world=(1<<22)-1,full=(1<<23)-1,cuts=[];
 for(const n of [22,23]) {
  const options=[];for(let k=n-20;k<=20;k++)options.push([k,n-k]);
  for(let a=1;a<n;a++)for(let b=1;b<=20;b++){const c=n-a-b;if(c>0&&c<=20&&a+b>20&&b+c>20)options.push([a,b,c]);}
  cuts[n]=options;
 }
 const scores={22:new Uint8Array(1<<22),23:new Uint8Array(1<<23)},codes={22:new Uint8Array(1<<22),23:new Uint8Array(1<<23)};
 function score(w,n) {
  let cached=scores[n][w];if(cached)return cached-1;
  let best=n===22?13:14,chosen=0;
  for(const [i,p] of cuts[n].entries()){let q=w,total=0;for(const k of p){total+=cap[q&((1<<k)-1)];q>>>=k;}if(total<best){best=total;chosen=i+1;}}
  scores[n][w]=best+1;codes[n][w]=chosen;return best;
 }
 const nearEdges=[],farInternal=[],all=allCrossings();
 for(let d=1;3*d<67;d++)for(let a=0;a+3*d<67;a++){
  let lo=0,hi=0,near=0,n=0;
  for(let j=0;j<4;j++){const p=a+j*d;if(p<32)lo|=1<<p;else if(p<45)hi|=1<<(p-32);else{near|=1<<(p-45);n++;}}
  if(n>=2)nearEdges.push({lo,hi,near});
 }
 for(let d=1;3*d<23;d++)for(let a=0;a+3*d<23;a++){
  let far=0;for(let j=0;j<4;j++)far|=1<<(a+j*d);
  farInternal.push({a:a+67,d,lo:0,hi:0,near:0,far,farCount:4});
 }
 const singles=all.filter(r=>r.farCount===1),multi=all.filter(r=>r.farCount>=2);
 const table=[],keys=new Map(),roots=[],stats={left:words.length,near_nodes:0,far_nodes:0,leaves:0,clashes:0,max_nodes:0,depth:0,immediate:0};
 function intern(row){const key=row.join(',');let id=keys.get(key);if(id===undefined){id=table.length;keys.set(key,id);table.push(row);}return id;}
 function leaf(mask,far){stats.leaves++;return intern([0,codes[22][mask],codes[23][far]]);}
 for(const num of words){
  const word=BigInt(num),lo=num|0,hi=Math.floor(num/2**32);let banned=0n;
  for(let d=1n;d<23n;d++)banned|=(word<<d)&(word<<(2n*d))&(word<<(3n*d));
  const permitted=Number((~(banned>>45n))&BigInt(world));
  if(score(permitted,22)+score(full,23)<=18){roots.push(leaf(permitted,full));stats.immediate++;continue;}
  const relevant=r=>(r.lo&lo)===r.lo&&(r.hi&hi)===r.hi&&(r.near&permitted)===r.near;
  const idxN=Array.from({length:22},()=>[]),idxF=Array.from({length:22},()=>[]);
  for(const r of nearEdges.filter(relevant))for(let t=r.near;t;){const b=t&-t;t^=b;idxN[31-Math.clz32(b)].push(r.near);}
  for(const r of singles.filter(relevant))for(let t=r.near;t;){const b=t&-t;t^=b;idxF[31-Math.clz32(b)].push(r);}
  let farRules,visited=0;
  function next(slot,mask,on,far){
   for(const edge of idxN[slot]){const left=edge&~on;if(left!==0&&(left&(left-1))===0)mask&=~left;}
   for(const r of idxF[slot])if((on&r.near)===r.near)far&=~r.far;
   return [mask,far];
  }
  function solve(on,mask,far,depth) {
   visited++;stats.near_nodes++;stats.depth=Math.max(stats.depth,depth);
   if(score(mask,22)+score(far,23)<=18)return leaf(mask,far);
   const undecided=mask&~on;
   if(undecided){
    let choice=0,rank=1e9,chN=0,chF=0;
    for(let bits=undecided;bits;){const b=bits&-bits;bits^=b;const index=31-Math.clz32(b);
     const [n,f]=next(index,mask,on|b,far),no=score(mask^b,22)+score(far,23),yes=score(n,22)+score(f,23);
     const s=Math.max(no,yes)*128+no+yes;
     if(s<rank){rank=s;choice=b;chN=n;chF=f;}
     if(opts.first)break;
    }
    return intern([1,45+31-Math.clz32(choice),solve(on,mask^choice,far,depth+1),solve(on|choice,chN,chF,depth+1)]);
   }
   if(!farRules)farRules=multi.filter(relevant);
   const edges=farRules.filter(r=>(r.near&on)===r.near&&(r.far&far)===r.far)
    .sort((a,b)=>a.farCount-b.farCount||a.far-b.far).concat(farInternal.filter(r=>(r.far&far)===r.far));
   function tail(maskF){
    stats.far_nodes++;
    if(score(on,22)+score(maskF,23)<=18)return leaf(on,maskF);
    const edge=edges.find(r=>(r.far&maskF)===r.far);if(!edge)throw Error("Physical counterexample "+num+" / "+on+" / "+maskF);
    let out=intern([2,edge.a,edge.d]);stats.clashes++;
    for(let pts=edge.far;pts;){const bit=pts&-pts;pts^=bit;
     out=intern([1,67+31-Math.clz32(bit),tail(maskF^bit),out]);
    }
    return out;
   }
   return tail(far);
  }
  roots.push(solve(0,permitted,full,0));stats.max_nodes=Math.max(stats.max_nodes,visited);
 }
 return {table,roots,cuts,stats};
}
function emitForest(data) {
 const buffer=[];
 function uint(i){if(!Number.isInteger(i)||i<0)throw Error('Invalid unsigned integer');while(i>=128){buffer.push(128+(i&127));i=Math.floor(i/128);}buffer.push(i);}
 uint(data.table.length);uint(data.roots.length);
 for(const [id,row] of data.table.entries()){
  const [kind,site,a,b]=row;
  if(kind===0){uint(0);uint(site*22+a);}
  else if(kind===1){uint(site-44);uint(id-a);uint(id-b);}
  else if(kind===2){uint(46+site);uint(a);}
  else throw Error('Unknown row type');
 }
 for(const root of data.roots)uint(root);
 return Uint8Array.from(buffer);
}
function readForest(bytes){
 let at=0;function uint(){let v=0,f=1;for(;;){if(at>=bytes.length||f>2**35)throw Error('Invalid code');const b=bytes[at++];v+=f*(b&127);if(b<128)return v;f*=128;}}
 const n=uint(),k=uint(),table=[];
 for(let i=0;i<n;i++){const t=uint();if(!t){const v=uint();table.push([0,Math.floor(v/22),v%22]);}
 else if(t<=45){const l=i-uint(),r=i-uint();if(l<0||r<0||l>=i||r>=i)throw Error('Bad reference');table.push([1,44+t,l,r]);}
 else table.push([2,t-46,uint()]);}
 const roots=Array.from({length:k},()=>uint());if(at!==bytes.length||roots.some(r=>r>=n))throw Error('Invalid roots');return {table,roots};
}

function recheck(words,table,roots,cuts) {
 const cap=stockCap20(),full=(1n<<90n)-1n,block=(1n<<45n)-1n;
 let packs=0,clashes=0,branches=0,maxDepth=0;
 function availability(on,off) {
  let banned=off;
  for(let d=1n;d<=29n;d++){
   const a=on<<d,b=on>>d,c=a<<d,e=b>>d;
   banned|=(a&c&(c<<d))|(b&e&(e>>d))|(a&b&e)|(a&c&b);
  }
  return full&~banned;
 }
 function bound(board,start,n,j) {
  if(j===0)return n===22?13:14;
  const widths=cuts[n][j-1];if(!widths||widths.reduce((a,b)=>a+b,0)!==n)throw Error('Invalid partition');
  let offset=start,total=0;
  for(const w of widths){if(w<1||w>20)throw Error('Width out of range');total+=cap[Number((board>>BigInt(offset))&((1n<<BigInt(w))-1n))];offset+=w;}
  return total;
 }
 function check(id,on,off,depth) {
  maxDepth=Math.max(maxDepth,depth);const [kind,j,x,y]=table[id];
  if(kind===0){const av=availability(on,off);if(bound(av,45,22,j)+bound(av,67,23,x)>18)throw Error('Invalid packing bound');packs++;return;}
  if(kind===2){if(!(x>=1&&j+3*x<90))throw Error('Ill-formed clash');for(let k=0;k<4;k++)if(!(on&(1n<<BigInt(j+k*x))))throw Error('Missing clash site');clashes++;return;}
  if(kind!==1||j>=90||x>=id||y>=id)throw Error('Invalid split');branches++;
  const site=1n<<BigInt(j);check(x,on,off|site,depth+1);check(y,on|site,off,depth+1);
 }
 if(roots.length!==words.length)throw Error('Root count mismatch');
 for(let i=0;i<words.length;i++)check(roots[i],BigInt(words[i]),0n,0);
 return {roots:roots.length,nodes:branches+clashes+packs,packs,branches,clashes,max_depth:maxDepth};
}
let bytes, table, roots;
const ref=forest([]);
if(operation==="build"){
  const result=forest(words);bytes=emitForest(result);writeFileSync(path,bytes);
  console.log(JSON.stringify(result.stats));
}else bytes=readFileSync(path);
({table,roots}=readForest(bytes));
const receipt=recheck(words,table,roots,ref.cuts);
console.log(JSON.stringify({range,start:ranges[range].first,stop:ranges[range].stop,bytes:bytes.length,
  sha256:createHash("sha256").update(bytes).digest("hex"),distinct_constructors:table.length,...receipt},null,2));
