function auditTorus(){
 const columns=[1,5,6,4,4,6,3,2,2,3,5,1],cell=(t,x)=>(columns[x%12]>>(t%3))&1;
 const phases=[];let updates=0;
 for(let t=0;t<3;t++)for(let x=0;x<12;x++){
   const expected=cell(t,x)^(cell(t,x+1)|cell(t,x+2));
   if(cell(t+1,x+1)!==expected)throw Error("local rule error at "+t+","+x);
   updates++;
 }
 for(let q=1;q<7;q++){
   const pair=columns.flatMap((v,x)=>v===q?[x]:[]);
   if(pair.length!==2)throw Error("expected two starts for "+q);
   const t=[0,1,2].find(t=>cell(t,pair[0])===0&&cell(t,pair[0]+1)!==cell(t,pair[1]+1));
   if(t===undefined)throw Error("missing white phase");
   phases.push({q,word:[0,1,2].map(i=>q>>i&1).join(""),starts:pair,white_phase:t,
     right_values:pair.map(x=>cell(t,x+1))});
 }
 return{columns,period:3,spatial_period:12,updates,phases}
}

function auditWhiteRigidity(maxP=11) {
 const rows=[];
 for(let p=1;p<=maxP;p++){
   const n=2**p,mask=n-1,total=n*n,seen=new Uint8Array(total),counts=new Uint32Array(n);
   const prior=new Set(),masked=new Set(),cycles=[];
   const f=s=>{const b=s>>>p,c=s&mask,rot=(b>>>1)|((b&1)<<(p-1));return ((rot^(b|c))<<p)|b};
   let onCycle=0;
   for(let start=0;start<total;start++)if(!seen[start]){
     let v=start;
     while(!seen[v]){seen[v]=1;v=f(v)}
     if(seen[v]===1){
       let len=0,entry=v;
       do{
         const b=v>>>p,c=v&mask,bits=(b<<p)|(b|c),ancestor=f(v);
         if(prior.has(ancestor)||masked.has(bits))throw Error("periodic right-extension rigidity fails");
         prior.add(ancestor);masked.add(bits);counts[b]++;onCycle++;len++;v=ancestor;
       }while(v!==entry);
       cycles.push(len);
     }
     v=start;
     while(seen[v]===1){seen[v]=2;v=f(v)}
   }
   const histogram={};
   for(const n of counts)histogram[n]=(histogram[n]||0)+1;
   rows.push({p,all_temporal_column_pairs:total,periodic_pairs:onCycle,spatial_cycle_lengths:cycles.sort((a,b)=>a-b),neighbor_count_histogram:histogram});
 }
 return rows;
}

function auditThreeTest(){
 let checks=0,containment=0,ambiguous=0;
 for(let k=1;k<=9;k++){
   const states=2**k,flags=Array.from({length:states},(_,i)=>1n<<BigInt(i));
   const full=(1n<<BigInt(states))-1n,even=full/3n;
   const images=[0,1].map(b=>flags.map((_,s)=>{
     const low=(((s<<1)|b)^(s|(s>>1)))&(states-1),high=(((s<<1)|b)^(s|(s>>1)|(1<<(k-1))))&(states-1);
     return flags[low]|flags[high];
   }));
   const cache=[new Map(),new Map()];
   function image(mask,b){if(!cache[b].has(mask)){let to=0n;for(let i=0;i<states;i++)if(mask&flags[i])to|=images[b][i];cache[b].set(mask,to)}return cache[b].get(mask)}
   for(let code=0;code<8;code++)for(let power=1;power<=5;power++){
     const w=Array.from({length:3*power},(_,i)=>code>>(i%3)&1);let a=full;
     for(let warmup=0;warmup<=8;warmup++){
       let m=a,failed=false;for(const b of w){if(!b&&(m&even)!==0n&&(m&(full^even))!==0n)failed=true;m=image(m,b)}
       if((a&m)!==m)throw Error("cycle containment");
       if(failed!==(code!==7))throw Error("three-cycle classification at "+[k,power,warmup,code]);
       containment++;checks++;if(failed)ambiguous++;a=m;
     }
   }
 }
 return{widths:[1,9],period_multipliers:[1,5],warmup_counts:[0,8],wall_codes:8,exact_full_powerset_checks:checks,containments:containment,observed_rejections:ambiguous,observed_acceptances:checks-ambiguous};
}

const {readFileSync}=await import("node:fs");
const {createHash}=await import("node:crypto");
const pinned=readFileSync(process.argv[2],"utf8");
if(createHash("sha256").update(pinned).digest("hex")!=="d49ed8342f9810711266d0be6ba75ccfde1d85e8eda7ecdabea1c4dabdc3b1de")throw Error("unexpected sponsor ether source");
const rows=JSON.parse(pinned.split("def ether3Table : List (List Bool) :=")[1].split("/--")[0].trim());
const witness=auditTorus();
for(let x=0;x<12;x++)for(let t=0;t<3;t++)if(rows[(x+9)%12][t]!==!!(witness.columns[x]>>t&1))throw Error("sponsor ether alignment mismatch");
const result={torus:witness,temporal_pairs:auditWhiteRigidity(11),three_cycle_powers:auditThreeTest()};
console.log(JSON.stringify(result,null,2));
