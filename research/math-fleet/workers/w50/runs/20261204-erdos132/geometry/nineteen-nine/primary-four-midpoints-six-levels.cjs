'use strict';
const {polynomial:{add,sub,sc,mul,sq,gcd,exclude,one}}=require('./primary-four-midpoints-seven-chords.cjs');
function permutations(a){return a.length?a.flatMap((x,i)=>permutations(a.filter((_,j)=>i!==j)).map(s=>[x,...s])):[[]];}
const key=a=>a.join(',');
function singleRun(){
 const witnesses=[];
 for(const q of permutations([1,3,5,7]))for(let mask=0;mask<16;mask++){
  const [a,b,u,v]=q.map((x,i)=>BigInt(mask>>i&1?-x:x));
  if((a+b)*(a+b)*(u*u+v*v-a*b)===4n*u*u*v*v)witnesses.push(q);
 }
 return {assignments:384,witnesses};
}
function doubleRun(){
 const variable=[0n,1n],positions=[-3,-1,1,3],xvalues=[-2,0,2].map(k=>[BigInt(k),1n]),records=[],hist={},out={angles:0,assignments:0,nondegenerate:0,roots:{}};
 for(const p of permutations(positions))for(let mask=0;mask<16;mask++){
  const [A,B,U,V]=p.map((k,i)=>sc([BigInt(k),1n],mask>>i&1?-1:1));
  const P=add(A,B),Q=sc(mul(U,V),2);if(!P.length)continue;
  let f=sub(mul(sq(P),sub(add(sq(U),sq(V)),mul(A,B))),sq(Q));
  const numbers=[A,B,U,V],bad=[P,Q,...numbers,...numbers.map(v=>sub(mul(sq(P),sq(v)),sq(Q))),
   ...numbers.flatMap((v,i)=>numbers.slice(i+1).map(w=>sub(sq(v),sq(w))))];
  if(!f.length)throw Error('moving AP cosine locus');
  for(const b of bad){f=exclude(f,b);if(f.length<=1)break;}
  if(f.length<=1)continue;out.angles++;
  const H=sub(sq(Q),mul(sq(P),sq(A))),K=sub(mul(P,mul(V,Q)),mul(sq(P),mul(A,U))),L=sub(mul(P,mul(U,Q)),mul(sq(P),mul(A,V)));
  const bank=xvalues.flatMap(v=>[v,sc(v,-1)]);
  for(const x1 of xvalues)for(const x2 of bank)for(const x3 of bank)for(const x4 of bank){
   out.assignments++;
   let g=gcd(f,sub(mul(H,x3),add(mul(K,x1),mul(L,x2))));if(g.length<=1)continue;
   g=gcd(g,sub(mul(H,x4),add(mul(L,x1),mul(K,x2))));if(g.length<=1)continue;
   const norm=sub(mul(sq(P),sub(mul(Q,add(sq(x1),sq(x2))),sc(mul(P,mul(A,mul(x1,x2))),2))),mul(add(Q,sc(P,2)),H));
   g=gcd(g,norm);if(g.length<=1)continue;
   out.nondegenerate++;const k=key(g);out.roots[k]=(out.roots[k]||0)+1;
  }
 }
 return out;
}
function run(){return {single:singleRun(),double:doubleRun()};}
if(require.main===module)process.stdout.write(JSON.stringify(run(),null,2)+'\n');
module.exports={run};
