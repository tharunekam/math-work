'use strict';
const alg=require('./seven-endpoint-distance-algebra.cjs');
const {pp}=require('../../certificates/nine-core-nine/fields/moving-124-polynomials.js');
const {rationalFactors}=require('./heptagon-integer-factors.cjs');
const {reducePalette}=require('./seven-endpoint-six-distance.cjs');
const {candidates,grade}=require('../../certificates/ten-core-nine/fields/modular-observers.js');
const {verifyFibers,field}=require('../../certificates/ten-core-nine/fields/fiber-identities.js');
function mixedRows(word,n=10,full=false,ambient=null){
 const w=Array.from(word,Number),q=ambient??(1+Math.max(...w)),D=Array.from({length:n},()=>Array(n).fill(0));let k=0;
 for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)D[a][b]=D[b][a]=1+w[k++];
 const linear=[],by=new Map(),G=D.map((r,a)=>r.map((z,b)=>{const v=Array.from({length:q},(_,i)=>(D[0][a]>i)+(D[0][b]>i)-(z>i)),tag=v.join(',');if(!by.has(tag)){by.set(tag,linear.length);linear.push(v);}return by.get(tag);}));
 const mon=new Map();for(let a=0;a<q;a++)for(let b=a;b<q;b++)for(let c=b;c<q;c++)mon.set((a*q+b)*q+c,mon.size);
 const pos=Array.from({length:q},(_,a)=>Array.from({length:q},(_,b)=>Array.from({length:q},(_,c)=>{const t=[a,b,c].sort((x,y)=>x-y);return mon.get((t[0]*q+t[1])*q+t[2]);})));
 const product=new Map();function prod(i,j,k){const seq=[i,j,k].sort((a,b)=>a-b),key=seq.join(',');let r=product.get(key);if(r)return r;
  r=new Int16Array(mon.size);const A=linear[i],B=linear[j],C=linear[k];for(let a=0;a<q;a++)if(A[a])for(let b=0;b<q;b++)if(B[b])for(let c=0;c<q;c++)if(C[c])r[pos[a][b][c]]+=A[a]*B[b]*C[c];product.set(key,r);return r;}
 const list=[];for(let a=1;a<n;a++)for(let b=a+1;b<n;b++)for(let c=b+1;c<n;c++)list.push([a,b,c]);const rows=[],seen=new Set();
 for(let h=0;h<list.length;h++){const [a,b,c]=list[h];for(let j=0;j<=h;j++){const [d,e,f]=list[j];if(!full&&!(c<=6&&f<=6)&&!(a===d&&b===e)&&!(a===d&&b<=3&&e<=3))continue;
  const p=prod(G[a][d],G[b][e],G[c][f]),r=prod(G[a][e],G[b][f],G[c][d]),s=prod(G[a][f],G[b][d],G[c][e]);
  const u=prod(G[a][d],G[b][f],G[c][e]),v=prod(G[a][f],G[b][e],G[c][d]),w=prod(G[a][e],G[b][d],G[c][f]);
  const row=Array.from({length:mon.size},(_,i)=>p[i]+r[i]+s[i]-u[i]-v[i]-w[i]);if(!row.some(Boolean))continue;const tag=row.join(',');if(!seen.has(tag)){seen.add(tag);rows.push(row);}
 }}return rows;
}
function fullRank(rows){if(!rows.length)return false;const p=1009,N=rows[0].length,B=Array(N),inv=new Uint16Array(p);inv[1]=1;for(let j=2;j<p;j++)inv[j]=(p-Math.floor(p/j)*inv[p%j]%p)%p;
 let rank=0;for(const row of rows){const r=Uint16Array.from(row,x=>(x%p+p)%p);for(let i=0;i<N;i++)if(r[i]){if(!B[i]){const q=inv[r[i]];for(let j=i;j<N;j++)r[j]=r[j]*q%p;B[i]=r;rank++;break;}const v=r[i],b=B[i];for(let j=i;j<N;j++)r[j]=(r[j]+p*p-v*b[j])%p;}
 if(rank===N)return true;}return false;}
function tenFields(word,full=false){
 const W=Array.from(word,Number),q=1+Math.max(...W),order=Array.from({length:q},(_,j)=>j),extra=[],rounds=[],rows=mixedRows(W,(1+Math.sqrt(1+8*W.length))/2,full);let cell;if(fullRank(rows))return {rounds,empty:"full cubic rank modulo 1009"};
 for(let i=0;i<12;i++){cell=alg.algebraMatrices(W,order,extra,rows);if(!cell.source||!cell.target){rounds.push([cell.source,cell.target]);break;}
  const more=alg.extraColon(cell);rounds.push([cell.source,cell.target,more.length]);if(!more.length)break;extra.push(...more);
 }
 if(!cell.source||!cell.target)return {rounds,empty:'zero projective fiber'};if(cell.source!==cell.target)return {rounds,open:'cubic dimensions differ'};
 const t=alg.projectiveAlgebra(cell);if(!t.rank)return {rounds,empty:'zero common image'};
 const spec=alg.spectralRecord(alg.normalizeByLargest(t)),factors=rationalFactors(pp.squarefree(spec.f.map(BigInt))).map(f=>f.map(String));
 return {rounds,rank:t.rank,spec,factors};
}
function gradeField(W,rec,minimumFresh=1){
 const K=field(rec.f),labels=rec.lengths.map(x=>K.coefficients(x));
 if(labels.some((x,i)=>K.isZero(x)||labels.slice(0,i).some(y=>K.eq(x,y))))return {empty:'colliding labels'};
 let p=1009;for(let k=0;k<40;k++){let c;try{c=candidates(W,rec,p,9);}catch(e){if(e.message==='bad Gram placement')return {empty:'inconsistent Gram field'};if(/degenerate template|singular modular/.test(e.message)){p+=100;continue;}throw e;}
  let proof;try{proof=verifyFibers(W,rec,c,true);}catch(e){if(!/collid|accidental|collapse|residue mismatch/.test(e.message))throw e;p=c.p+2;continue;}
  c.nonpins=c.nonpins.filter(b=>b.fresh.length>=minimumFresh);const h=grade(c,19,9);return {p:c.p,z:c.z,positiveSlots:c.nonpins.length,generators:proof.checkedGenerators,maximumThrough19:Math.max(...Object.keys(h).map(Number)),at19:h[19]||null};
 }return {open:'no faithful reduction in first forty tests'};
}
function solve(word,full=false){const h=tenFields(word,full);if(!h.spec)return {word,...h};return {word,rounds:h.rounds,rank:h.rank,polynomial:h.spec.f,grades:h.factors.map(f=>({f,...gradeField(Array.from(word,Number),reducePalette(f,h.spec.polys))}))};}
module.exports={mixedRows,tenFields,gradeField,solve};
if(require.main===module)console.log(JSON.stringify(solve(process.argv[2],process.argv[3]==='full')));
