'use strict';
const {tenFields}=require('./ten-core-seven-to-nineteen-nine.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {candidates}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
const {E6,resolver}=require('./seven-core-transversal-index.cjs');
const {canonicalMetric}=require('./canonical-small-metric.cjs');
function subsets(n,k){const h=[];function rec(w,s){if(w.length===k){h.push(w.slice());return;}for(let i=s;i<n;i++){w.push(i);rec(w,i+1);w.pop();}}rec([],0);return h;}
function fullOld(word,rec,small,target=10){
 if(target!==9&&target!==10)throw Error('expected nine or ten old-palette sites');
 const W=Array.from(word,Number),n=(1+Math.sqrt(1+8*W.length))/2,K=field(rec.f),L=rec.lengths.map(t=>K.coefficients(t));if(L.some((x,i)=>K.isZero(x)||L.slice(0,i).some(y=>K.eq(x,y))))return {empty:'labels coincide'};
 let c,p=1009;for(let i=0;i<40;i++){try{c=candidates(W,rec,p,7);break;}catch(e){if(e.message==='bad Gram placement')return {empty:'inconsistent Gram placement'};if(/degenerate template|singular modular/.test(e.message)){p+=100;continue;}throw e;}}
 if(!c)return {open:'no planar reduction'};const q=new Map(c.labels.map((v,j)=>[v,j])),xs=[...c.pins,...c.nonpins.map(w=>w.x)],M=xs.map((x,i)=>xs.map((y,j)=>i===j?-1:q.get(c.dist(x,y)))),old=Array.from({length:n},(_,i)=>i),extra=target-n,R=small?resolver(small):null,witnesses=new Set();let compatible=0;
 const pick8=subsets(target,8),pick7=R?subsets(target,7):[],pairs8=subsets(8,2),pairs7=subsets(7,2),allPairs=subsets(target,2);
 function consider(t){const S=old.concat(t);compatible++;
  for(const h of pick8){let mask=0;for(const [i,j]of pairs8)mask|=1<<M[S[h[i]]][S[h[j]]];if(mask!==127)return;}
  for(const h of pick7){const a=h.map(i=>S[i]);let mask=0;for(const [i,j]of pairs7)mask|=1<<M[a[i]][a[j]];if(mask!==127&&!R.accepts(E6.map(([i,j])=>M[a[i]][a[j]]),a.slice(0,6).map(i=>M[i][a[6]])))return;}
  witnesses.add(canonicalMetric(allPairs.map(([i,j])=>M[S[i]][S[j]]),target));
 }
 function scan(t,lo){if(t.length===extra){consider(t);return;}for(let i=lo;i<xs.length;i++)if(t.every(j=>M[i][j]!==undefined)){t.push(i);scan(t,i+1);t.pop();}}
 scan([],n);return {p:c.p,z:c.z,additional:c.nonpins.length,compatible,words:[...witnesses]};
}
function grade(word,book,full=false){const h=tenFields(word,full);if(!h.spec)return {word,...h};
 return {word,rounds:h.rounds,rank:h.rank,grades:h.factors.map(f=>({f,...fullOld(word,reducePalette(f,h.spec.polys),book)}))};}
module.exports={fullOld,grade};
