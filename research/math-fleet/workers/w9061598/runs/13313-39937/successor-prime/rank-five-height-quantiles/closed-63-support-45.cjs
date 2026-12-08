"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const {seed}=require("../replay-rank-five-2p50.cjs");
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

function rank45Windows(graph,seed,limit=2500000){
 const values=[...graph.roots,...graph.candidates.map(x=>BigInt(x.q))],ix=new Map(values.map((p,i)=>[String(p),i])),sup=graph.candidates.map(r=>r.support.map(p=>ix.get(p))),tips=new Set([0,1,2]);
 for(const p of seed.slice(1)){const j=ix.get(String(p));for(const t of sup[j-3])if(!tips.delete(t))throw Error('invalid seed');tips.add(j)}
 const initialNumer=seed.reduce((s,p)=>s*(BigInt(p)+1n),4194304n),initialDenom=seed.reduce((s,p)=>s*BigInt(p),4196191n);
 const rmin=22169901989008385n,H=2n**400n,cor=[H,H,H,H,H,rmin*rmin];
 const cn=cor.reduce((a,b)=>a*(b+1n),1n),cd=cor.reduce((a,b)=>a*b,1n);
 const hi=Array.from({length:33},(_,h)=>{const exponents=[...Array(Math.max(0,h-12)).fill(56),56,57,58,58,59,66,69,69,69,69,69,69];return exponents.reduce(([a,b],k)=>[a*(1n<<BigInt(k)),b*((1n<<BigInt(k))-1n)],[cn,cd])});
 function first(x){let a=3,b=values.length;while(a<b){const m=(a+b)>>1;if(values[m]<x)a=m+1;else b=m}return a}
 let nodes=0,over=0,empty=0,aborted=false;const survivors=[],counts={};
 function dfs(last,tset,rn,rd,row){if(aborted)return;if(++nodes>limit){aborted=true;return}
   const len=row.length,k=20-len,h=32-len;if(k<0||h<12)throw Error("support accounting");const [num,den]=hi[h];if(rn*num>=rd*den){
     survivors.push(row.map(String));counts[len]=(counts[len]||0)+1;
   }
   if(!k)return;
   const dy=rd*hi[12][1],gap=dy-rn*hi[12][0],qMax=gap>0n?BigInt(k)*dy/gap:(1n<<56n)-1n;
   const nextFloor=rn/(rd-rn)+1n,lo=first(nextFloor>last?nextFloor:last);let used=0;
   for(let j=lo;j<values.length&&values[j]<=qMax;j++){const ss=sup[j-3];if(!ss.every(t=>tset.has(t)))continue;
     const q=values[j],n=rn*(q+1n),d=rd*q;if(n>=d){over++;continue}const next=new Set(tset);for(const t of ss)next.delete(t);next.add(j);
     used++;dfs(q+1n,next,n,d,[...row,q]);if(aborted)return;
   }if(!used)empty++;
 }
 dfs(2n**24n-1n,tips,initialNumer,initialDenom,seed.map(BigInt));return {nodes,over,empty,aborted,counts,survivors};
}

function ratioChains(bits){
 const cutoff=(1n<<BigInt(bits))-1n, r0=22169901989008385n;
 if((cutoff+1n)/r0>=446n)throw Error("the power-of-two multiplier proof needs a new analysis");
 const prime=[];for(let t=2;t<=251;t++)if(prime.every(p=>t%p))prime.push(t);
 function extend(A,B,word,prefix,all){const val=BigInt(A)*r0-BigInt(B);if(val>=cutoff)return;
  const line=[...prefix,{A,B,word}];all.push(line);
  for(let j=2;BigInt(j)*val-1n<cutoff;j*=4)extend(j*A,j*B+1,word.concat(Math.log2(j)),line,all);
 }
 const options=[];for(let a=2;;a+=2){const A=2**a;if(BigInt(A)*r0-1n>=cutoff)break;const paths=[[]];extend(A,1,[a],[],paths);options.push(paths)}
 let combinations=0,consistent=0,rawMax=0,max=0,attaining=null;const obstructions={},ratios={};
 function walk(i,F,chosen){if(i<options.length){for(const line of options[i])walk(i+1,[...F,...line],[...chosen,line.map(x=>x.word)]);return}
  combinations++;rawMax=Math.max(rawMax,F.length);
  const residues={};
  for(const l of prime){let a=[];
   for(let v=1;v<l;v++){if(39936%l===0&&v!==13313%l)continue;if(F.every(x=>(x.A*v-x.B)%l!==0))a.push(v)}
   if(a.length===0){obstructions[l]=(obstructions[l]||0)+1;return}
   if(l<=19)residues[l]=a;
  }
  const [num,den]=F.reduce(([u,v],x)=>{const q=BigInt(x.A)*r0-BigInt(x.B);return [u*(q+1n),v*q]},[1n,1n]);const prev=ratios[F.length];if(!prev||num*BigInt(prev.den)>den*BigInt(prev.num))ratios[F.length]={num:String(num),den:String(den),chain:chosen};consistent++;if(F.length>max){max=F.length;attaining={chains:chosen,residues}}
 }
 walk(0,[],[]);return {bits,cutoff:String(cutoff),lowerRInclusive:String(r0),roots:options.length,options:options.map(v=>v.length),combinations,consistent,rawMax,max,ratios,obstructions,attaining,consequenceAtLeast:12-max};
}

function tighterRows(graph,all,words,heights){const M=2n**56n-1n,T=2n**63n-1n,r0=22169901989008385n,H=2n**400n,cN=(H+1n)**5n*(r0*r0+1n),cD=H**5n*r0*r0;const values=[...graph.roots.map(BigInt),...graph.candidates.map(x=>BigInt(x.q))],ids=new Map(values.map((p,i)=>[String(p),i])),sup=graph.candidates.map(x=>x.support.map(s=>ids.get(s)));let start=3;while(values[start]<M)start++;const flags=new Uint32Array(values.length),bd=heights.map(n=>(1n<<BigInt(n))-1n),ar=Object.entries(words.ratios).map(([m,v])=>[Number(m),BigInt(v.num),BigInt(v.den)]);let gen=0;
 const results=[];for(const base of all){let below=0,keep=0,maxNamed=0;const idsKeep=[],counts={};for(let idx=0;idx<base.check.survivors.length;idx++){const xs=base.check.survivors[idx];gen++;const tips=new Set([0,1,2]);for(const s of xs.slice(1)){const j=ids.get(s);for(const t of sup[j-3])if(!tips.delete(t))throw Error('invalid low profile');tips.add(j)}for(const i of tips)flags[i]=gen;
   const h=32-xs.length,kmax=h-12;const qs=[];for(let i=start;i<values.length&&qs.length<kmax;i++){if(!sup[i-3].every(j=>flags[j]===gen))continue;flags[i]=gen;qs.push(values[i])}maxNamed=Math.max(maxNamed,qs.length);
   let n=4194304n*cN,d=4196191n*cD;for(const q0 of xs){let q=BigInt(q0);n*=q+1n;d*=q}for(const u of bd){n*=u+1n;d*=u}
   let okay=false;for(let k=0;k<=qs.length&&!okay;k++){for(const [m,nr,dr]of ar){const f=h-k-m-bd.length;if(f<0)continue;if(n*nr*(T+1n)**BigInt(f)>=d*dr*T**BigInt(f)){okay=true;break}}
     if(k<qs.length){n*=qs[k]+1n;d*=qs[k]}}
   if(okay){idsKeep.push(idx);keep++;counts[xs.length]=(counts[xs.length]||0)+1}else below++;
 }results.push({seed:base.seed,incoming:base.check.survivors.length,kept:keep,below,maxNamed,counts,indices:idsKeep})}return results}
const rd=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const graph=b=>candidateGraph(rd("../all-depth-regular-pool/large-tips/pool-"+b+".json").labels);
const at56=graph(56),rows=seed.kept.map((xs,i)=>({seed:i,check:rank45Windows(at56,xs)}));
assert(rows.every(x=>!x.check.aborted));
const res=tighterRows(graph(63),rows,ratioChains(63),[66,69,69,69,69,69,69]);
const saved=rd("closed-63-support-45.json");assert.deepEqual(res,saved.rows);
const shortest=res.flatMap(z=>z.indices.filter(i=>rows[z.seed].check.survivors[i].length===16).map(i=>({seed:z.seed,idx:i,primes:rows[z.seed].check.survivors[i]})));
assert.deepEqual(shortest,saved.shortest);assert.equal(res.reduce((s,x)=>s+x.kept,0),4591);console.log(saved.counts);
