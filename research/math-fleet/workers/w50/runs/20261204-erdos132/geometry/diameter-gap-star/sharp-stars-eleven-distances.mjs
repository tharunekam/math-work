import { pathToFileURL } from 'node:url';
import { PP, Q, Z0, Z1, differences, masks, minus, plus, pseudo, rows, scale, times } from './sharp-stars-generic-rank.mjs';
import { SCALE, actualLists, ceil, comparisons, deriv, evsign, exactDiv, floor, iAdd, iDiv, iEval, iMul, iPoly, ic, inside, labelsByIndex, permittedRows, primitive, resultants, squareRoot, strip, sturm, survivors, sylvester, variation, zgcd } from './sharp-stars-low-order.mjs';

function allRootBoxes(raw){
 const p=strip(raw);if(p.length<2)return [];
 const q=exactDiv(p,zgcd(p,deriv(p))), seq=sturm(q);
 const a=floor(23n*SCALE,100n),b=ceil(SCALE,3n),result=[],stack=[[a,b,0]];
 while(stack.length){
  const [lo,hi,dep]=stack.pop(),num=variation(seq,lo,SCALE)-variation(seq,hi,SCALE);if(!num)continue;
  if(dep>=57&&num===1){result.push([lo,hi]);continue}
  const mid=(lo+hi)/2n;if(evsign(q,mid,SCALE)===0){const fact=primitive([-mid,SCALE]);return allRootBoxes(exactDiv(q,fact)).concat([[mid,mid]]);}
  if(mid===lo)throw Error('root boxes coincide');stack.push([mid,hi,dep+1],[lo,mid,dep+1]);
 }
 return result;
}function removeAtRoot(f,candidate,kI){
 const key=candidate.p, rp=key.split(',').map(BigInt);
 function zeroAtRoot(q){if(!q.length)return true;const g=zgcd(rp,q);if(g.length<2)return false;
  if(kI[0]===kI[1])return evsign(g,kI[0],SCALE)===0;
  const st=sturm(g);return variation(st,kI[0],SCALE)-variation(st,kI[1],SCALE)>0;}
 let poly=f.map(Q);
 for(const [label,h]of masks.filter(m=>['b high','d high','mirror'].includes(m[0]))){
  while(poly.length>=h.length){
   const [q,r]=pseudo(poly,h);
   if(r.every(([a,b])=>!b.length&&zeroAtRoot(a))){poly=q;continue;}
   if(r.length!==2||r[1][1].length||zeroAtRoot(r[1][0]))break;
   const fromMask=pseudo(h,r)[1], [qo,rf]=pseudo(poly,r);
   if(fromMask.concat(rf).some(([a,b])=>b.length||!zeroAtRoot(a)))break;
   poly=qo;
  }
 }
 return poly.map(v=>v[0]);
}
function verifyCandidateAt(candidate,required,kI){
 const ss=iEval(PP,kI);if(ss[0]<=0n)throw Error('radical ambiguity');
 const sI=[squareRoot(ss[0]*SCALE),squareRoot(ss[1]*SCALE)+1n];
 const ext=([a,b])=>iAdd(iEval(a,kI),iMul(sI,iEval(b,kI)));
 const vals=rows.map(r=>({n:r.n.map(ext),d:r.d.map(ext)}));
 const needed=new Set(candidate.sets.flat());
 const kz0=iEval(Z0,kI),kz1=iEval(Z1,kI);const lower=iDiv(kz1,iMul(ic(3),iMul(kz0,kI)));
 const f=comparisons.map((q,i)=>needed.has(i)?removeAtRoot(q.f,candidate,kI).map(v=>iEval(v,kI)):[]);
 let total=0,rank=0,pruned=0,deepest=0,unresolved=[];
 for(const tuple of candidate.sets){
  const stack=[[0,0n,ceil(SCALE,3n)]];
  while(stack.length){
   const [depth,lo,hi]=stack.pop(),T=[lo,hi];deepest=Math.max(deepest,depth);
   if(hi<lower[0]||lo>kI[1]){pruned++;continue}
   if(tuple.some(j=>{const x=iPoly(f[j],T);return x[0]>0n||x[1]<0n})){pruned++;continue}
   const ranges=vals.map(q=>iDiv(iPoly(q.n,T),iPoly(q.d,T))).sort((a,b)=>a[1]<b[1]?-1:a[1]>b[1]?1:0);let count=0,last=null;
   for(const [low,high] of ranges){if(last===null||low>last){count++;last=high}}
   if(count>=required){rank++;continue}
   if(depth>=43){unresolved.push([tuple,Number(lo)/Number(SCALE),count]);continue}
   const m=(lo+hi)/2n;stack.push([depth+1,lo,m],[depth+1,m,hi]);
  }
 }
 return {rootBox:kI.map(String),tuples:candidate.sets.length,pruned,rank,deepest,unresolved};
}

function verifyEleven(){
const base=survivors(resultants,2), candidates=actualLists(base);
const specialZero=base.zsets.filter(set=>actualLists({polys:[{p:'',sets:[set]}]}).length);
if(JSON.stringify(specialZero)!=='[[8,11]]')throw Error('unexpected reciprocal curve');
const swap=[Z1,minus(Z1,Z0),scale(Z0,3)];
const swapIdx=comparisons.length;comparisons.push({f:swap});
const swapCandidates=[],swapInfo=[];
for(const name of permittedRows){
 const ix=rows.findIndex(e=>e.name===name);
 const hit=differences.find(o=>(o.i===ix&&o.j===2)||(o.j===ix&&o.i===2));
 const A0=hit.p.map(c=>c[0]),B0=hit.p.map(c=>c[1]);
 function productT(a,b){const h=Array.from({length:a.length+b.length},()=>[]);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)h[i+j]=plus(h[i+j],times(a[i],b[j]));while(h.length&&!h.at(-1).length)h.pop();return h}
 const sqA=productT(A0,A0),sqB=productT(B0,B0),norm=Array.from({length:Math.max(sqA.length,sqB.length)},(_,i)=>minus(sqA[i]||[],times(PP,sqB[i]||[])));
 while(norm.length&&!norm.at(-1).length)norm.pop();
 const nr=comparisons.length;comparisons.push({f:norm});
 let R=primitive(sylvester(swap,norm));if(!R.length)throw Error('identical swap '+name);R=strip(R);
 const count=inside(R);if(count)swapCandidates.push({p:R.join(','),sets:[[swapIdx,nr]]});
 swapInfo.push([name,R.length-1,count]);
}

function frameRecords(cases,required){
 return cases.map(c=>({polynomial:c.p,forests:c.sets,roots:allRootBoxes(c.p.split(',').map(BigInt)).map(b=>verifyCandidateAt(c,required,b))}));
}
const targets=[['finite',candidates],['reciprocal',swapCandidates]], outputs={};
for(const [name,tests] of targets){
 const run=frameRecords(tests,11);
 if(run.some(c=>c.roots.some(r=>r.unresolved.length)))throw Error('unresolved '+name);
 outputs[name]={polynomials:run.length,rootCount:run.reduce((s,c)=>s+c.roots.length,0),forests:tests.reduce((s,c)=>s+c.sets.length,0),maximumDepth:Math.max(...run.flatMap(c=>c.roots.map(r=>r.deepest))),records:run};
}
return outputs;
}
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
 console.log(JSON.stringify(verifyEleven(),null,2));
}
export { allRootBoxes, removeAtRoot, verifyCandidateAt };
