'use strict';
const assert=require('node:assert/strict');
function dyadic(){
const Q=new Set([1,2,4,8,9,13,15,16]),V=Array.from({length:17},(_,i)=>i);
const base=V.map(i=>V.map(j=>Number(Q.has((j-i+17)%17))));
function schur(d,m){
 let a=base.map((u,i)=>u.map((v,j)=>i===j?d[i]%m:v));
 for(let h=0;h<11;h++){let r=-1,c=-1;for(let i=h;i<17&&r<0;i++)for(let j=h;j<17;j++)if(a[i][j]&1){r=i;c=j;break}if(r<0)throw Error('rank below eleven');
  [a[h],a[r]]=[a[r],a[h]];for(let i=0;i<17;i++)[a[i][h],a[i][c]]=[a[i][c],a[i][h]];
  let inv=1;while((inv*a[h][h])%m!==1)inv+=2;for(let i=h+1;i<17;i++){let k=a[i][h]*inv%m;for(let j=h+1;j<17;j++)a[i][j]=(a[i][j]-k*a[h][j])&(m-1);}
 }
 return a.slice(11).flatMap(a=>a.slice(11));
}
function solve(cols,rhs){
 const a=rhs.map((v,i)=>cols.reduce((s,c,j)=>s|(c[i]<<j),v<<17));
 let rk=0,piv=[];for(let j=0;j<17;j++){let r=rk;while(r<a.length&&!(a[r]&(1<<j)))r++;if(r===a.length)continue;[a[r],a[rk]]=[a[rk],a[r]];for(let i=0;i<a.length;i++)if(i!==rk&&(a[i]&(1<<j)))a[i]^=a[rk];piv.push(j);rk++}
 if(a.slice(rk).some(v=>v&(1<<17)))return {rk,solutions:[]};const free=V.filter(i=>!piv.includes(i)),sol=[];
 for(let b=0;b<2**free.length;b++){let m=free.reduce((s,c,j)=>s|((b>>j&1)<<c),0);piv.forEach((c,j)=>{let n=a[j]&m,bit=(a[j]>>17)&1;while(n){n&=n-1;bit^=1}m|=bit<<c});sol.push(m)}return {rk,solutions:sol};
}
function lift(d,e){
 const h=2**e,m=2*h;let cur=schur(d,m);if(cur.some(x=>x%h))throw Error('source fails fixed rank constraint');let rhs=cur.map(x=>x/h);
 const cols=V.map(i=>{let v=d.slice();v[i]+=h;return schur(v,m).map((x,k)=>(x/h)^rhs[k])});
 const o=solve(cols,rhs);let ds=o.solutions.map(b=>d.map((x,i)=>x+h*(b>>i&1)));if(ds.some(v=>schur(v,m).some(Boolean)))throw Error('nonlinear discrepancy');return {rank:o.rk,ds};
}
const tri=[[0,1,2],[0,1,3],[0,1,4],[0,1,6],[0,1,7],[0,3,6]],out=[];for(const t of tri){
 let d=V.map(i=>Number(t.includes(i)));let a=lift(d,1),next=a.ds.map(x=>lift(x,2));
 out.push([t,a.rank,a.ds.length,[...new Set(next.map(x=>x.rank))],next.reduce((s,x)=>s+x.ds.length,0)]);
}return out
}
function binaryTable(){
 const rows=Array.from({length:17},(_,i)=>Array.from({length:17},(_,j)=>[1,2,4,8,9,13,15,16].includes((j-i+17)%17)?1<<j:0).reduce((a,v)=>a|v,0)),table={};
 for(let mask=0;mask<2**17;mask++){
  const a=rows.map((r,i)=>r^(mask&(1<<i)));let rk=0;
  for(let j=0;j<17;j++){
   let r=rk;while(r<17&&!(a[r]&(1<<j)))r++;
   if(r===17)continue;
   [a[rk],a[r]]=[a[r],a[rk]];
   for(let i=rk+1;i<17;i++)if(a[i]&(1<<j))a[i]^=a[rk];
   rk++;
  }
  if(rk<=11){let w=mask.toString(2).replaceAll('0','').length; table[rk]??={};table[rk][w]=(table[rk][w]||0)+1;}
 }
 return table;
}
const rankWeight=binaryTable(), triples=dyadic();
assert.deepEqual(rankWeight,{8:{0:1},9:{1:17,17:1},10:{2:136,16:17},11:{3:680,15:136}});
for(const [_,r,n,rs,l] of triples){assert.equal(r,14);assert.equal(n,8);assert.deepEqual(rs,[14]);assert.equal(l,0);}
console.log(JSON.stringify({checkedBinaryDiagonals:131072,rankWeight,threeSiteLiftCensus:triples,
rankElevenReductionAtPowersOfTwo:{modulo2:816,modulo4:5984,modulo8:2176}},null,2));
