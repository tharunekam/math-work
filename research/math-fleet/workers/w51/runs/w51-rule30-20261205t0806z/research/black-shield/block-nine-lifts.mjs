import {readFile} from "node:fs/promises";

async function certifyNine(delay) {
 const width=20,size=2**width,mask=size-1;
 const groups=Array.from({length:10},()=>[]);
 for(let word=0;word<size;word++){const d=delay[word%128];if(d>=7)groups[d].push(word);}
 let sampledBase=0,integerLifts=0;
 function physical(word,d,bits){let row=BigInt(word);for(let i=0;i<d;i++)row=(2n*row+1n)^(row|(row>>1n));return Number((row>>2n)%2n**BigInt(bits));}
 function baseReset(word,d){let x=word;for(let i=0;i<d;i++)x=(((x<<1)|1)^(x|(x>>>1)))>>>0;const y=(x>>>2)&mask;
  if(word%65521===7){sampledBase++;if(y!==physical(word,d,width))throw Error("Base reset disagreed");}return y;}
 function reset(word,d,w){let x=word>>>0,y=Math.floor(word/4294967296);
  for(let i=0;i<d;i++){const low=(((x<<1)|1)^(x|(x>>>1)|(y<<31)))>>>0;y=(((y<<1)|(x>>>31))^(y|(y>>>1)))>>>0;x=low;}
  const value=((((x>>>2)|(y<<30))>>>0)+(y>>>2)*4294967296)%2**w;
  if(value!==physical(word,d,w))throw Error("Refined reset disagreed");integerLifts++;return value;}
 const saved=new Map();
 function base(pattern){const key=pattern.join("");if(saved.has(key))return saved.get(key);
  const d=pattern[0],active=new Uint8Array(size);let states=[];
  if(pattern.length===1){states=groups[d];for(const x of states)active[x]=1;}
  else{const following=base(pattern.slice(1)),known=new Uint8Array(2**(width-d-2)),knownMask=known.length-1;
   for(const y of following.states)known[y&knownMask]=1;
   if(following.states.length)for(const x of groups[d]){
    if(!known[baseReset(x,d)&knownMask])continue;
    for(let h=0;h<2**(d+2);h++)if(following.active[baseReset(x+h*size,d)]){states.push(x);active[x]=1;break;}
   }
  }
  const result={active,states};saved.set(key,result);return result;
 }
 const patterns=[];
 function generate(p,remaining){if(p.length===9){patterns.push(p);return;}
  for(let deficit=0;deficit<=remaining;deficit++)generate([...p,9-deficit],remaining-deficit);
 }
 generate([],2);
 if(patterns.length!==55)throw Error("Deficit enumeration failed");
 const baseCounts=patterns.map(p=>[p.join(""),base(p).states.length]);
 const survivors=patterns.filter(p=>base(p).states.length).sort((a,b)=>base(b).states.length-base(a).states.length);
 const refinements=[];
 for(const pattern of survivors){
  const stages=pattern.map((_,i)=>base(pattern.slice(i))),memo=Array.from({length:31},()=>Array.from({length:9},()=>new Map()));
  const footprint=[0,0,0,0,0,0,0,0,7];
  for(let i=7;i>=0;i--)footprint[i]=footprint[i+1]+pattern[i]+2;
  let probes=0;
  function possible(x,w,i){
   if(!stages[i].active[x%size])return false;
   if(w===width)return true;
   if(w>=footprint[i]){
    let current=x;
    for(let j=i;j<9;j++){if(delay[current%128]!==pattern[j])return false;if(j<8)current=reset(current,pattern[j],w);}
    return true;
   }
   const cache=memo[w][i];if(cache.has(x))return cache.get(x);
   let pass=false;
   if(possible(x%2**(w-1),w-1,i))for(let h=0;h<2**(pattern[i]+2);h++){
    probes++;
    if(possible(reset(x+h*2**w,pattern[i],w),w,i+1)){pass=true;break;}
   }
   cache.set(x,pass);return pass;
  }
  let current=stages[0].states;const levels=[[20,current.length,0]];
  for(let w=21;w<=30&&current.length;w++){const next=[];
   for(const x of current)for(const v of [x,x+2**(w-1)])if(possible(v,w,0))next.push(v);
   current=next;levels.push([w,current.length,probes]);
  }
  if(current.length)throw Error("Unresolved path "+pattern.join(""));
  refinements.push({pattern:pattern.join(""),levels});await Promise.resolve();
 }
 return{length:9,minimum_excluded_total:79,total_patterns:patterns.length,base_width:20,base_counts:baseCounts,
  refinements,tested_base_resets_with_unbounded_integers:sampledBase,checked_refined_resets_with_unbounded_integers:integerLifts,
  exact_maximum:78,below_witness:"654855055012659",ten_upper_by_appending_one:87,ten_witness:"6229368305319923",
  kernel_verified:false,root_proved:false};
}

const path=process.argv[2];if(!path)throw Error("Supply W51BlackPairDelay.lean");
const t=BigInt((await readFile(path,"utf8")).match(/private def table : Nat := (\d+)/)[1]);
const delay=Array.from({length:128},(_,i)=>Number(t>>BigInt(4*i)&15n));
const report=await certifyNine(delay);
for(const [word,n,target] of [[report.below_witness,9,78],[report.ten_witness,10,87]]){
 let x=BigInt(word),sum=0;for(let i=0;i<n;i++){const d=delay[Number(x%128n)];sum+=d;for(let j=0;j<d;j++)x=(2n*x+1n)^(x|(x>>1n));x>>=2n;}
 if(sum!==target)throw Error("Ground witness failed");
}
console.log(JSON.stringify(report,null,2));
