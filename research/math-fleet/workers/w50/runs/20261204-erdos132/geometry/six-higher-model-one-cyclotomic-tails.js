'use strict';
const {bank,dec,cyclo}=require('./six-higher-eight-pin-curve-sieve.js');
const {zmat,nztrim,prodZ,diffZ,gbig}=require('./six-higher-model-nine-projection.js');
const {modelOneSix,modelOneUnit}=require('./six-higher-model-one-reflected-spokes.js');
const {physicalCosine}=require('./six-higher-model-one-step-projection.js');
function cyclotomicField(n){
 const f=cyclo(n).map(BigInt),d=f.length-1,reduce=p=>{p=p.slice();for(let i=p.length-1;i>=d;i--){const z=p[i];if(z)for(let j=0;j<d;j++)p[i-d+j]-=z*f[j];}p.length=Math.min(p.length,d);return nztrim(p);},mul=(a,b)=>reduce(prodZ(a,b)),sub=diffZ,add=(a,b)=>diffZ(a,b.map(x=>-x)),Z=[],one=[1n];
 const clean=p=>{p=p.slice();while(p.length&&!p.at(-1).length)p.pop();if(!p.length)return p;const g=p.flat().reduce(gbig,0n);return g>1n?p.map(a=>a.map(t=>t/g)):p;};
 const cast=P=>clean(P.map(reduce)),pow=Array(n);pow[0]=one;for(let j=1;j<n;j++)pow[j]=mul(pow[j-1],[0n,1n]);
 function divideV(P,Q,wantQ){P=P.slice();if(!Q.length)throw Error('zero divisor');let quotient=[];while(P.length>=Q.length){const i=P.length-Q.length,A=P.at(-1),B=Q.at(-1);if(wantQ){quotient=quotient.map(v=>mul(v,B));while(quotient.length<=i)quotient.push([]);quotient[i]=add(quotient[i],A);}
 const R=P.map(t=>mul(t,B));for(let j=0;j<Q.length;j++)R[i+j]=sub(R[i+j],mul(Q[j],A));while(R.length&&!R.at(-1).length)R.pop();P=wantQ?R:clean(R);}
 if(wantQ&&P.length)throw Error('inexact field quotient');return wantQ?clean(quotient):clean(P);}
 function gcd(P,Q){while(Q.length){const r=divideV(P,Q,false);[P,Q]=[Q,r];}return clean(P);}
 const trimG=(P,Q)=>{if(!Q.length)return [];for(;;){if(P.length<2)return P;const t=gcd(P,Q);if(t.length<2)return P;P=divideV(P,t,true);}};
 return {f,pow,mul,add,sub,cast,gcd,trimG};}
function cyclotomicMasks(chart,n,words){const K=cyclotomicField(n),B=modelOneSix(chart),old=bank(chart),as=M=>[...M].map(([k,v])=>[...dec(k),v]),mat=t=>K.cast(zmat(t));const forbidden=[];
 for(let i=0;i<old.L.length;i++){forbidden.push(mat(as(old.L[i])));for(let j=0;j<i;j++)forbidden.push(mat(as(old.merge(old.L[i],old.L[j],-1))));}
 const records=[];for(const word of words){const a=B.diff.find(q=>q.i===word[0]&&q.j===word[1]),b=B.diff.find(q=>q.i===word[2]&&q.j===word[3]),z=B.gen(a,b);
 let g=K.gcd(mat(z.first),mat(z.second));if(!g.length){records.push({word,all:true});continue;}for(const F of [...forbidden,mat(modelOneUnit(chart,a,b)),[[],[1n]]])g=K.trimG(g,F);
 const candidates=[];if(g.length>1)for(const q of B.diff){let h=g;for(const E of B.extra(a,b,q)){h=K.gcd(h,mat(E));if(h.length<2)break;}if(h.length>1)candidates.push(h);}
 records.push({word,polys:candidates.map(g=>g.map(p=>p.map(String)))});}
 return records;}
function finalTailCensus(chart,supports,graded){const orders=new Map([[0,12],[1,6],[27,7],[29,9],[31,11]]),details=[];let visited=0,ordinaryLeaves=0,tailBoxes=0,cap=0;
 if(graded.length!==supports.length||graded.some((q,i)=>q.index!==i))throw Error('missing support');for(const r of graded){const row=supports[r.index];if(r.roots.length!==row.realRoots.length||r.poly.join()!==row.poly.join())throw Error('support identity');
 for(const x of r.roots){visited+=x.visited;ordinaryLeaves+=x.closed;cap=Math.max(cap,x.closedUpper);tailBoxes+=x.pending.length;}
 const wordMap=new Map(r.roots.flatMap(x=>x.pending.flatMap(y=>y.words)).map(w=>[w.join(),w]));if(!wordMap.size)continue;const n=orders.get(r.index);if(!n)throw Error('ungraded order');const phi=cyclo(n).map(BigInt),trace=physicalCosine(phi);if(2*(row.poly.length-1)!==phi.length-1||trace.join()!==row.poly.join())throw Error('primitive trace fingerprint');
 const checks=cyclotomicMasks(chart,n,[...wordMap.values()]);if(checks.some(q=>q.all||q.polys.length))throw Error('nonempty genuine observer mask');
 details.push({support:r.index,order:n,boxes:r.roots.reduce((t,x)=>t+x.pending.length,0),excludedWords:checks.map(q=>q.word)});}
 return {higherHostRepresentative:1,higherSections:48,firstPairRecords:1568,realStepSupports:supports.length,realStepTraces:supports.reduce((n,q)=>n+q.realRoots.length,0),visitedVBoxes:visited,ordinaryLeaves,largestExtraBoundOnOrdinaryLeaves:cap,tailBoxes,wordOrderChecks:details.reduce((n,q)=>n+q.excludedWords.length,0),details};}
module.exports={cyclotomicField,cyclotomicMasks,finalTailCensus};
if(require.main===module){const chart=require('./six-higher-torus-charts.js').torus(require('./six-circular-angular-sections.json').higherSections[1]),supports=require('./six-higher-model-one-concurrent-steps.json'),graded=Array.from({length:23},(_,i)=>require('./six-higher-model-one-intervals/steps-'+String(i*5).padStart(3,'0')+'.json')).flat();console.log(JSON.stringify(finalTailCensus(chart,supports,graded)));}
