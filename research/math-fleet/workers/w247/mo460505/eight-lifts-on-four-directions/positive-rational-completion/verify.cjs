#!/usr/bin/env node
"use strict";

function residualCandidates(stars,sections){
 const n=66,pair=(a,b)=>{const hi=Math.max(a,b),lo=Math.min(a,b);return hi*(hi-1)/2+lo;},
 used=new Uint8Array(2145),counts=new Uint32Array(2145),forces=Array.from({length:2145},()=>new Set());
 for(const B of stars)for(let i=1;i<B.length;i++)for(let j=0;j<i;j++){const p=pair(B[i],B[j]);if(used[p])throw Error('pencil pair repeated');used[p]=1;}
 for(const S of sections)for(const [a,b,c]of S){forces[pair(a,b)].add(c);forces[pair(a,c)].add(b);forces[pair(b,c)].add(a);}
 const xs=Array.from({length:n},(_,i)=>i).filter(i=>i>=4),rows=[],inside=new Uint8Array(n),B=[];
 function enumerate(available){if(B.length===6){for(let i=1;i<6;i++)for(let j=0;j<i;j++)for(const c of forces[pair(B[i],B[j])])if(!inside[c])return;
  let code=0;for(const b of B)code=code*66+b;rows.push(code);for(let i=1;i<6;i++)for(let j=0;j<i;j++)counts[pair(B[i],B[j])]++;return;
 }for(let i=0;i<=available.length-(6-B.length);i++){const b=available[i],next=[];let bad=false;
  for(const a of B)for(const c of forces[pair(a,b)])if(c<b&&!inside[c]){bad=true;break;}if(bad)continue;
  for(let j=i+1;j<available.length;j++)if(!used[pair(b,available[j])])next.push(available[j]);
  B.push(b);inside[b]=1;enumerate(next);inside[b]=0;B.pop();
 }}
 enumerate(xs);const hist={},rare=[];for(let b=1;b<n;b++)for(let a=0;a<b;a++){const i=pair(a,b);if(!used[i]){hist[counts[i]]=(hist[counts[i]]??0)+1;if(counts[i]<5)rare.push([a,b,counts[i]]);}}
 return {rows,hist,rare};
}

function physicalCandidateCensus(codes,sections,signs){
 const index=L=>L.slice().sort((a,b)=>a-b).join(','),equalTriple=(a,b)=>index(a)===index(b);
 function localCompletion(required){
  const pair=(a,b)=>12*Math.max(a,b)+Math.min(a,b);
  const rows=[],cells=[],owners=Array.from({length:144},()=>[]);
  for(let c=2;c<12;c++)for(let b=1;b<c;b++)for(let a=0;a<b;a++){
   if((a>>1)===(b>>1)||(b>>1)===(c>>1))continue;
   const row=[a,b,c],keys=[pair(a,b),pair(a,c),pair(b,c)],r=rows.length;
   rows.push(row);cells.push(keys);for(const key of keys)owners[key].push(r);
  }
  const used=new Set(),selected=[];
  function choose(r){if(cells[r].some(p=>used.has(p)))return false;for(const p of cells[r])used.add(p);selected.push(r);return true;}
  function undo(r){selected.pop();for(const p of cells[r])used.delete(p);}
  for(const L of required){
   const r=rows.findIndex(row=>equalTriple(row,L));
   if(r<0)throw Error('invalid required line');
   if(!selected.includes(r)&&!choose(r))throw Error('inconsistent prescribed rows');
  }
  function solve(){
   if(selected.length===20)return true;
   let best=null;
   for(let key=0;key<144;key++){if(!owners[key].length||used.has(key))continue;
    const live=owners[key].filter(r=>cells[r].every(p=>!used.has(p)));
    if(!live.length)return false;if(!best||live.length<best.length)best=live;
   }
   for(const r of best){choose(r);if(solve())return true;undo(r);}return false;
  }
  if(!solve())throw Error('no local rooted completion');
  return Array.from({length:6},(_,j)=>[12,2*j,2*j+1]).concat(selected.map(r=>rows[r]));
 }

 const supports=sections.map(T=>new Set(T.flat())),negative=signs.map(S=>new Set(S)),cache=new Map(),orders={},bad=[];
 for(const [r,code] of codes.entries()){let c=code;const B=Array(6);for(let j=5;j>=0;j--){B[j]=c%66;c=Math.floor(c/66);}const req=[];
  for(let k=0;k<sections.length;k++){let L=[];for(let j=0;j<6;j++)if(supports[k].has(B[j]))L.push(2*j+Number(negative[k].has(B[j])));if(L.length===3)req.push(L);else if(L.length>1)throw Error('invalid secant');}
  orders[req.length]=(orders[req.length]??0)+1;if(req.length<2)continue;const key=req.map(index).sort().join('|');if(!cache.has(key)){let ok=true;try{localCompletion(req);}catch(e){ok=false;}cache.set(key,ok);}if(!cache.get(key))bad.push(r);
 }return {orders,templateCount:cache.size,bad};}

function gramForPencil(codes,stars){
 const pair=(a,b)=>{const h=Math.max(a,b);return h*(h-1)/2+Math.min(a,b);},used=new Uint8Array(2145);for(const B of stars)for(let i=1;i<6;i++)for(let j=0;j<i;j++)used[pair(B[i],B[j])]=1;
 const by=Array.from({length:2145},()=>[]),actual=new Uint16Array(15*codes.length);
 for(let r=0;r<codes.length;r++){let c=codes[r];const B=Array(6);for(let j=5;j>=0;j--){B[j]=c%66;c=Math.floor(c/66);}let t=0;for(let i=1;i<6;i++)for(let j=0;j<i;j++){const p=pair(B[i],B[j]);actual[15*r+t++]=p;by[p].push(r);}}
 const groups=new Map(),id=new Int16Array(2145).fill(-1),cls=[];for(let p=0;p<2145;p++)if(!used[p]){const tag=by[p].join(',');if(!groups.has(tag)){groups.set(tag,cls.length);cls.push([]);}const j=groups.get(tag);id[p]=j;cls[j].push(p);}
 const n=cls.length,G=new Int32Array(n*n),J=new Int16Array(15);let maxd=0;
 for(let r=0;r<codes.length;r++){let m=0;for(let t=0;t<15;t++){const j=id[actual[15*r+t]];let found=false;for(let s=0;s<m;s++)if(J[s]===j)found=true;if(!found)J[m++]=j;}
  for(let i=0;i<m;i++){for(let j=0;j<m;j++)G[n*J[i]+J[j]]++;}maxd=Math.max(maxd,m);}
 return {n,G,cls,actual,id,maxd};
}

function shiftedGramBound(gram,shift=1,power=18){
 const {n,G}=gram,L=new Float64Array(n*n),V=new Int32Array(n*n),scale=2**power;
 let minPivot=Infinity,maxdiag=0,maxL=0;
 for(let i=0;i<n;i++){
  const ri=i*n;maxdiag=Math.max(maxdiag,G[ri+i]);for(let j=0;j<=i;j++){const rj=j*n;let s=G[ri+j]-(i===j?shift:0);for(let k=0;k<j;k++)s-=L[ri+k]*L[rj+k];
   if(i===j){minPivot=Math.min(minPivot,s);if(!(s>0))return {n,cut:i,minPivot,maxdiag};L[ri+j]=Math.sqrt(s);}else L[ri+j]=s/L[rj+j];V[ri+j]=Math.round(scale*L[ri+j]);maxL=Math.max(maxL,Math.abs(V[ri+j]));}
 }
 const off=new Float64Array(n),diag=new Float64Array(n);let maxAbsProducts=0;
 for(let i=0;i<n;i++){const ri=i*n;for(let j=0;j<=i;j++){const rj=j*n;let sum=0,absSum=0;for(let k=0;k<=j;k++){const p=V[ri+k]*V[rj+k];sum+=p;absSum+=Math.abs(p);}if(!Number.isSafeInteger(absSum))throw Error('unsafe integer accumulation');maxAbsProducts=Math.max(absSum,maxAbsProducts);const residual=G[ri+j]*scale*scale-sum;
  if(i===j)diag[i]=residual;else{off[i]+=Math.abs(residual);off[j]+=Math.abs(residual);}}
 }
 let lower=Infinity;for(let i=0;i<n;i++){if(!Number.isSafeInteger(off[i])||!Number.isSafeInteger(diag[i]))throw Error('unsafe final bound');lower=Math.min(lower,diag[i]-off[i]);}
 return {n,shift,power,minPivot,maxdiag,maxL,maxAbsProducts,gershgorinNumerator:lower,gershgorinDenominator:scale*scale};
}

const fs = require("node:fs");
const path = require("node:path");
const witness = JSON.parse(fs.readFileSync(path.join(__dirname,"../eight-cap-witness.json"),"utf8"));
const meta = JSON.parse(fs.readFileSync(path.join(__dirname,"certificate.json"),"utf8"));
const stars = witness.rootBlocks.filter(B=>B.some(v=>v<4));
if(stars.length!==46 || [0,1,2,3].some(p=>stars.filter(B=>B.includes(p)).length!==13))
  throw Error("the four full pencils changed");
const pool = residualCandidates(stars,witness.sections);
const physical=physicalCandidateCensus(pool.rows,witness.sections,witness.negativeDirections);
if(physical.bad.length)throw Error("incompatible residual physical root plane");
const gram=gramForPencil(pool.rows,stars);
const bound=shiftedGramBound(gram,meta.gramShift,18);
const raw=Buffer.concat(meta.parts.map(p=>Buffer.from(fs.readFileSync(path.join(__dirname,p),"utf8").trim(),"base64")));
if(raw.length!==meta.bytesPerWeight*pool.rows.length)throw Error("incorrect number of weights");
const totals=new Float64Array(2145),numerators=[];
for(let r=0;r<pool.rows.length;r++){
  const weight=raw.readUIntLE(meta.bytesPerWeight*r,meta.bytesPerWeight);
  numerators.push(weight);for(let j=0;j<15;j++)totals[gram.actual[15*r+j]]+=weight;
}
let norm=0,maxResidual=0;
for(const cls of gram.cls){const total=totals[cls[0]];
  if(!Number.isSafeInteger(total)||!cls.every(p=>totals[p]===total))throw Error("unsafe sum or different equivalent equations");
  const residual=meta.denominator-total;norm+=residual**2;maxResidual=Math.max(maxResidual,Math.abs(residual));}
if(!Number.isSafeInteger(norm))throw Error("residual square sum is not safe");
const minimum=Math.min(...numerators),maximum=Math.max(...numerators);
const P=BigInt(bound.gershgorinNumerator),Q=BigInt(bound.gershgorinDenominator);
if(P<=0n||BigInt(minimum)**2n*P**2n<=BigInt(gram.maxd)*BigInt(norm)*Q**2n)
  throw Error("strict positivity not certified");
const output={fixedPencilBlocks:stars.length,residualCandidates:pool.rows.length,
 residualPairEquations:gram.cls.reduce((s,C)=>s+C.length,0),distinctPairEquations:gram.n,
 solutionDimension:pool.rows.length-gram.n,minPairCandidates:Math.min(...Object.keys(pool.hist).map(Number)),
 rootPlaneRequirements:physical.orders,locallyCheckedSignatures:physical.templateCount,
 lowerNumerator:bound.gershgorinNumerator,lowerDenominator:bound.gershgorinDenominator,
 denominator:meta.denominator,minimum,maximum,maxResidual,residualSquared:norm,
 maxColumnNormSquared:gram.maxd};
if(JSON.stringify(output)!==JSON.stringify(meta.receipt))throw Error("exact receipt mismatch");
console.log(JSON.stringify(output,null,2));
