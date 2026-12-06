import {readFile} from "node:fs/promises";

function preceding34(state){
 const word=state*2;let lo=word>>>0,hi=Math.floor(word/4294967296);
 for(let i=0;i<2;i++){lo^=(lo>>>1)|(lo>>>2)|(hi<<31)|(hi<<30);hi^=(hi>>>1)|(hi>>>2);}
 for(let i=2;i<17;i++)lo^=(lo>>>1)|(lo>>>2);
 return word%17179869184+((lo^(state>>>12))&1);
}

function independent34(state){let word=BigInt(state)*2n;for(let i=0;i<17;i++)word^=(word>>1n)|(word>>2n);return Number((BigInt(state)*2n+((word^(BigInt(state)>>12n))&1n))%2n**34n);}

async function survey(seeds,step){
 const expected=new Set(seeds),cycles=new Map(),words=new Map(),summary=[];
 let maximum=0,applied=0;
 for(const low of seeds){
  const known=new Set();let count=0,miss=0,localMax=0;
  for(let tail=0;tail<16384;tail++){
   const input=low+tail*1048576,path=[],pos=new Map();
   let state=input;while(!known.has(state)&&!pos.has(state)){
    pos.set(state,path.length);path.push(state);state=step(state);
   }
   if(pos.has(state)){
    const ago=pos.get(state),loop=path.slice(ago);let least=loop[0];for(const x of loop)least=Math.min(least,x);
    if(!cycles.has(least)){
     const hits=loop.filter(x=>expected.has(x%1048576));
     cycles.set(least,{least,period:loop.length,critical_words:hits});
     for(const w of hits)words.set(w,{w,least,period:loop.length});
    }
   }
   for(const w of path)known.add(w);count+=path.length;if(!path.length)miss++;localMax=Math.max(localMax,path.length);
   if((tail&2047)===2047)await new Promise(r=>setTimeout(r,0));
  }
  maximum=Math.max(maximum,localMax);applied+=count;summary.push({low,sources:16384,distinct_visited:known.size,previously_seen_inputs:miss,longest_new_path:localMax});
 }
 return{sources:seeds.length*16384,successor_evaluations:applied,longest_new_path:maximum,groups:summary,cycles:[...cycles.values()].sort((x,y)=>x.least-y.least),critical_periodic_words:[...words.values()].sort((x,y)=>x.w-y.w)};
}

async function extensions(seeds,step,limit=512){
 let cur=new Float64Array(seeds.length*16384),origin=new Uint8Array(cur.length);
 for(let j=0;j<seeds.length;j++)for(let k=0;k<16384;k++){const i=j*16384+k;cur[i]=seeds[j]+k*1048576;origin[i]=j;}
 const stats=[],last=Array(seeds.length).fill(0),witness=Array(seeds.length).fill(0);let branches=0;
 for(let k=0;k<=limit&&cur.length;k++){
  if(cur.length>3500000)throw Error("frontier > 3.5 million at "+k);
  const counts=Array(seeds.length).fill(0);
  for(let i=0;i<cur.length;i++){const j=origin[i];counts[j]++;last[j]=k;witness[j]=cur[i];}
  stats.push({k,count:cur.length,by_seed:counts});const out=new Float64Array(2*cur.length),labs=new Uint8Array(2*cur.length);let used=0;
  for(let i=0;i<cur.length;i++){
   const v=cur[i],a=Math.floor(v/2),b=a+8589934592;
   if(step(a)===v){out[used]=a;labs[used++]=origin[i];}
   if(step(b)===v){out[used]=b;labs[used++]=origin[i];}
  }
  branches+=2*cur.length;cur=out.subarray(0,used);origin=labs.subarray(0,used);
  if((k%16)===0)await new Promise(r=>setTimeout(r,0));
 }
 return{seeds,stats,last,witness,branches,remaining:cur.length};
}

async function ternary(seeds,budget,depthmax=38){
 const mask=(1n<<58n)-1n,front=(1n<<24n)-1n;
 function reject(ones,zeros){const expect1=ones>>13n,expect0=zeros>>13n;for(let i=0;i<17;i++){
   const black=(ones>>1n)|(ones>>2n),white=(zeros>>1n)&(zeros>>2n);
   const a=(ones&white)|(zeros&black),b=(ones&black)|(zeros&white);ones=a;zeros=b;
  }return ((ones&expect0)|(zeros&expect1))&front;
 }
 const out=[];for(const seed of seeds){let count=0,dead=0,mx=0;const counts=[];const init=BigInt(seed),base=(1n<<20n)-1n;
   function visit(depth,ones,zeros){if(count>=budget)return false;count++;mx=Math.max(mx,depth);counts[depth]=(counts[depth]||0)+1;if(reject(ones,zeros)){dead++;return true;}if(depth>=depthmax)return false;let b=1n<<BigInt(20+depth);
    return visit(depth+1,ones,zeros|b)&&visit(depth+1,ones|b,zeros);
   }
   const complete=visit(0,init,base^init);out.push({seed,count,dead,mx,complete,counts});await new Promise(r=>setTimeout(r,0));
 }return out;
}

const comp=JSON.parse(await readFile(new URL("critical-cycle-compatibility.json",import.meta.url),"utf8")).all_critical_components.cyclic;
if(comp.length!==1||comp[0].states!==48)throw Error("critical component identity changed");
const seeds=[...new Set(comp[0].links.flat())].sort((a,b)=>a-b);
for(let a=0;a<65536;a++){
 const w=(a*773659+12967333)%2**34;
 if(preceding34(w)!==independent34(w))throw Error("predecessor implementations disagree");
}
const cycles=await survey(seeds,preceding34);
const edges=await extensions(seeds,preceding34);
const bounds=await ternary(seeds,100000);
if(cycles.critical_periodic_words.length||edges.remaining||edges.stats.length!==24||!bounds.every(x=>x.complete))throw Error("obstruction failed");
const i=edges.last.indexOf(23);let right=edges.witness[i],word=BigInt(right);
for(let k=0;k<23;k++){right=preceding34(right);word=2n*word+BigInt(right%2);}
function mismatch(w){let v=w;for(let t=0;t<17;t++)v^=(v>>1n)|(v>>2n);return (v^(w>>13n))%2n**24n;}
const witness={prefix:edges.seeds[i],terminal:edges.witness[i],width:57,word:String(word),mask_without_extra_bit:String(mismatch(word)),mask_with_extra_bit:String(mismatch(word+2n**57n)),n:23};
if(witness.prefix!==Number(word%2n**20n)||witness.mask_without_extra_bit!=="8388608"||witness.mask_with_extra_bit!=="8388608")throw Error("sharp 23-position witness failed");
const receipt={width:20,translation:{time:17,shift:4,first_offset:13,test_count:24},source_prefixes:seeds,successor_orbits:cycles,inverse_cones:edges,ternary:bounds,sharp_witness:witness,reference_predecessor_checks:65536,kernel_verified:false,root_proved:false};
console.log(JSON.stringify(receipt,null,2));
