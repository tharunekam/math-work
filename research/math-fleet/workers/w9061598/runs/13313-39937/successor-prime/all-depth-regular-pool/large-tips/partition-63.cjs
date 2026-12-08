"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {seed}=require("../../replay-rank-five-2p50.cjs");
function dyadicSplit(tips,required,limit=1000000){
 const ss=[...tips].sort((a,b)=>a<b?-1:1),S=ss.reduce((a,b)=>a*b,1n),L=Number(required);
 const v2=n=>{let s=0;while(!(n&1n)){s++;n>>=1n}return s};
 if(L<=2)return {possible:true,remaining:"1",splits:0,tests:0};
 const hMax=S>>BigInt(L-2);let splits=0,tests=0,witness=null,exhausted=false;
 function visit(start,h){if(witness||exhausted)return;if(++splits>limit){exhausted=true;return}
   const W=S/h;if(W>1n){const smallBound=v2(W-1n),exp=Math.max(1,L-smallBound),M=1n<<BigInt(exp),last=W/(M-1n);
    const first=(-W)&(M-1n);for(let y=first;y<=last;y+=M){if(++tests>limit){exhausted=true;return}
      if(W%y===0n&&v2(y+1n)+v2(W/y+1n)>=L){witness={unused:String(h),d1:String(y),d2:String(W/y)};return}}
   }
   for(let i=start;i<ss.length;i++){const h2=h*ss[i];if(h2>hMax)break;visit(i+1,h2);if(witness||exhausted)return}
 }
 if(hMax>=1n)visit(0,1n);
 return {possible:!!witness||exhausted,exhausted,maxUnused:String(hMax),splits,tests,witness};
}
function candidateGraph(labels){
 const marks=[13313n,39937n,1238926361552897n],raw=labels.map(BigInt),roots=[223n,607n,3967n],allFactors=[...new Set([...roots,...raw])].sort((a,b)=>a<b?-1:1);
 const one=1n;let D=one;function gcd(a,b){while(b)[a,b]=[b,a%b];return a}
 for(const t of allFactors){if(gcd(D,t)!==one||marks.some(m=>gcd(t,m)!==one))throw Error("non-coprime simple factor");D*=t}
 const permanent=new Set(roots.map(String)),candidates=[],rejections={square:0,unreachable:0};
 for(const q of raw){if(q<=3967n)continue;let h=q+1n,a=0,M=one;
   while(!(h&one)){h>>=one;a++}for(const m of marks)while(h%m===0n){h/=m;M*=m}
   const support=[];let square=false;
   for(const t of allFactors){if(t>h)break;if(h%t!==0n)continue;support.push(t);h/=t;while(h%t===0n){h/=t;square=true}}
   if(h!==one)throw Error("unrecognized successor factor of "+q);if(square){rejections.square++;continue}
   if(support.reduce((x,y)=>x*y,one)*(one<<BigInt(a))*M!==q+one)throw Error("incorrect decomposition");
   if(support.some(t=>!permanent.has(String(t)))){rejections.unreachable++;continue}
   if(support.some(t=>t>=q))throw Error("cycle");
   permanent.add(String(q));
   const weight=128*a+(M===one?0:(M**64n).toString(2).length);
   candidates.push({q:String(q),a,M:String(M),support:support.map(String),weight});
 }
 return {roots,candidates};
}
function refineSeed(labels,seed,limit=20000,existingGraph=null,assignment=""){
 const {roots,candidates}=existingGraph||candidateGraph(labels),id=new Map(roots.map((p,i)=>[String(p),i])),values=[...roots,...candidates.map(r=>BigInt(r.q))];
 for(let i=3;i<values.length;i++)id.set(String(values[i]),i);
 const ix=candidates.map(r=>r.support.map(p=>id.get(p))), tips0=new Set([0,1,2]);
 const min=2n**24n-1n,V=values.length,beta=[3,5,7,19,31,223,607,3967].map(q=>{let h=q+1,n=0;while(h%2===0){n++;h/=2}return n}).reduce((a,b)=>a+b,0);
 let val0=beta;for(const p of seed.slice(1)){const j=id.get(String(p));for(const x of ix[j-3])if(!tips0.delete(x))throw Error("seed conflict");tips0.add(j);val0+=candidates[j-3].a}
 const T=2n**56n-1n,u=2n**43n,repeat=[2n**64n,13313n**6n,39937n**6n,u*u,u*u,u*u];
 const outsiderExponents=[56,57,58,58,59,59,60,60,62,62,63],outsideNumerator=outsiderExponents.reduce((a,e)=>a*(1n<<BigInt(e)),1n),outsideDenominator=outsiderExponents.reduce((a,e)=>a*((1n<<BigInt(e))-1n),1n);
 const correctionN=repeat.reduce((a,b)=>a*(b+1n),outsideNumerator),correctionD=repeat.reduce((a,b)=>a*b,outsideDenominator);
 const scale=1n<<70n,charges=values.map(q=>Number((scale+q-1n)/q)),harmonic=new Float64Array(V);
 const rN=seed.reduce((a,b)=>a*(BigInt(b)+1n),4194304n),rD=seed.reduce((a,b)=>a*BigInt(b),4196191n);
 const possible=new Int32Array(V);let generation=1;for(const t of tips0)possible[t]=1;
 const accessible=[];for(let j=3;j<V;j++)if(values[j]>=min&&ix[j-3].every(t=>possible[t])){possible[j]=1;accessible.push(j)}
 const freq=new Int32Array(V);for(const j of accessible)for(const t of ix[j-3])freq[t]++;
 const credits=new Int32Array(V);let splitCalls=0,unusedProducts=0,divisorTests=0;let nodes=0,capacityPruned=0,overPruned=0,underPruned=0,terminal=0,aborted=false,counter=null,maxClear=0,maxDepth=0;
 function visit(a,tips,tipProduct,val,numer,denom,chosen,depth){if(aborted||counter)return;if(++nodes>limit){aborted=true;return}maxDepth=Math.max(maxDepth,chosen.length);
   if(numer>=denom){overPruned++;return}
   const base=943+val+tipProduct.toString(2).length;const stamp=++generation;for(const t of tips)possible[t]=stamp;
   let first=-1;const live=[];for(let k=a;k<accessible.length;k++){const j=accessible[k];const u=ix[j-3];if(!u.every(t=>possible[t]===stamp))continue;possible[j]=stamp;live.push(j);if(first<0&&u.every(t=>tips.has(t)))first=k}
   let bound=Infinity;
   for(let mode=0;mode<4;mode++){for(const j of live)credits[j]=0;for(const t of tips)credits[t]=0;let sum=0;for(let i=live.length-1;i>=0;i--){const j=live[i],sup=ix[j-3],cost=candidates[j-3].weight+credits[j];if(!sup.length){sum+=cost;continue}
        const gap=cost-sup.reduce((s,t)=>s+credits[t],0);if(gap<=0)continue;
        const t=mode===0?sup.at(-1):mode===1?sup[0]:sup.reduce((x,y)=>(mode===2?freq[x]>freq[y]:freq[x]<freq[y])?x:y);credits[t]+=gap;
     }for(const t of tips)sum+=credits[t];bound=Math.min(bound,base+Math.ceil(sum/64));if(bound<3329)break;}
   if(bound<3329){capacityPruned++;maxClear=Math.max(maxClear,bound);return}
   let least=Infinity;
   for(let mode=0;mode<2;mode++){for(const j of live)harmonic[j]=0;for(const t of tips)harmonic[t]=0;let mass=0;for(let i=live.length-1;i>=0;i--){const j=live[i],ss=ix[j-3],charge=charges[j]+harmonic[j];
     if(!ss.length){mass+=charge;continue}const gap=charge-ss.reduce((s,t)=>s+harmonic[t],0);if(gap<=0)continue;const p=mode===0?ss[0]:ss.at(-1);harmonic[p]+=gap;}
     for(const t of tips)mass+=harmonic[t];if(Number.isSafeInteger(mass))least=Math.min(least,mass);}
   if(Number.isFinite(least)&&BigInt(least)<scale&&numer*correctionN*scale<denom*correctionD*(scale-BigInt(least))){underPruned++;return}
   
   if(first<0){terminal++;if(tipProduct.toString(2).length>4000){counter={unverifiedWidth:true,tipBits:tipProduct.toString(2).length};return}const exact=dyadicSplit([...tips].map(i=>values[i]),3329-942-val);splitCalls++;unusedProducts+=exact.splits;divisorTests+=exact.tests;if(!exact.possible){maxClear=Math.max(maxClear,3328);return}counter={prefix:seed,extra:chosen.map(j=>String(values[j])),actualBound:base,knownValuation:val,exact};return}
   const j=accessible[first],ss=ix[j-3],t2=new Set(tips);let tp=tipProduct;for(const t of ss){if(!t2.delete(t)||tp%values[t])throw Error('missing tip');tp/=values[t]}
   t2.add(j);if(depth>=assignment.length||assignment[depth]==="1")visit(first+1,t2,tp*values[j],val+candidates[j-3].a,numer*(values[j]+1n),denom*values[j],[...chosen,j],depth+1);
   if(depth>=assignment.length||assignment[depth]==="0")visit(first+1,tips,tipProduct,val,numer,denom,chosen,depth+1);
 }
 visit(0,tips0,[...tips0].reduce((a,j)=>a*values[j],1n),val0,rN,rD,[],0);
 return {nodes,splitCalls,unusedProducts,divisorTests,capacityPruned,overPruned,underPruned,terminal,aborted,maxDepth,maxClear,counter};
}
const rd=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),"utf8"));
const pp=rd("pool-63.json").labels,graph=candidateGraph(pp);
if(require.main===module)for(const file of fs.readdirSync(path.join(__dirname,"dyadic-63")).filter(x=>/^tree-/.test(x))){const r=rd("dyadic-63/"+file);for(const entry of r.blocks)assert.deepEqual(refineSeed(pp,seed.kept[r.seed],r.limit,graph,entry.assignment),entry.report);console.log(file);}
module.exports={refineSeed,candidateGraph};
