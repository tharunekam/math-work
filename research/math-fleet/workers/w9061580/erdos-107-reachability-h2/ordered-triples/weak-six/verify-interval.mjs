import assert from 'node:assert/strict';
import {literalBad} from './gluing.mjs';
import {intervalChoices} from './interval-completions.mjs';
function compiledSix(n){
 const id=new Map();let at=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)for(let k=j+1;k<n;k++)id.set([i,j,k].join(','),at++);
 const groups=new Map();
 for(let mask=0;mask<1<<n;mask++){const v=[];for(let i=0;i<n;i++)if(mask>>i&1)v.push(i);if(v.length<2)continue;
  const key=[v[0],v.at(-1),v.length].join('/');let pattern=0;
  for(let i=0;i+2<v.length;i++)pattern|=1<<id.get(v.slice(i,i+3).join(','));
  if(!groups.has(key))groups.set(key,[]);groups.get(key).push(pattern)}
 const terms=[];for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let h=2;h<=6;h++){
  for(const x of groups.get([a,b,h].join('/'))||[])for(const y of groups.get([a,b,8-h].join('/'))||[])if(!(x&y))terms.push([x,y])}
 return {terms,id,length:at};
}
function testIntervalSlicing(n,u,v,compiled,literal){
 const {terms,id,length}=compiled,atom=(a,b,c)=>1<<id.get([a,b,c].join(','));
 let variables=0;const inside=[];for(let j=u+1;j<v;j++){inside.push(j);variables|=atom(u,j,v)}
 const fixed=((1<<length)-1)^variables,unary=terms.filter(([p,q])=>{const overlap=(p|q)&variables;return !(overlap&(overlap-1))});
 const surround=Array.from({length:n},(_,i)=>i).filter(i=>i<u||v<i);
 const windows=surround.map(z=>inside.map(i=>z<u?atom(z,u,i):atom(i,v,z)));
 const histogram={};let checked=0,survivors=0,contexts=0;const free=[];
 for(let m=0;m<1<<inside.length;m++)free.push(inside.reduce((s,i,j)=>s|(m>>j&1?atom(u,i,v):0),0));
 for(let anchor=fixed;;anchor=(anchor-1)&fixed){
  let yes=0,no=0,dead=false;
  for(const [p,q] of unary)if((anchor&(p&fixed))===(p&fixed)&&!(anchor&q)){
   if(p&variables)no|=p&variables;else if(q&variables)yes|=q&variables;else{dead=true;break}
  }
  const exterior=windows.map(w=>w.reduce((s,b,i)=>s|(!(anchor&b)?1<<i:0),0));let count=0;
  for(let m=0;m<free.length;m++){
   const bits=free[m],valid=!dead&&((bits&yes)===yes)&&!(bits&no)&&exterior.every(z=>(m&z)===m||(m&z)===z);
   if(valid!==!literal[anchor|bits])throw Error('interval rule disagrees with literal predicate');
   checked++;if(valid){survivors++;count++}
  }
  const compress=m=>inside.reduce((s,i,j)=>s|(m&atom(u,i,v)?1n<<BigInt(j):0n),0n);
  if((dead?0n:intervalChoices(inside.length,compress(yes),compress(no),exterior.map(BigInt)))!==BigInt(count))throw Error('cardinality count mismatch');
  contexts++;histogram[count]=(histogram[count]||0)+1;if(!anchor)break;
 }
 return {u,v,variables:inside.length,contexts,checked,survivors,histogram};
}
const t=compiledSix(6),bad=literalBad(6);
const rows=[[0,3],[0,4],[1,4]].map(([u,v])=>testIntervalSlicing(6,u,v,t,bad));
assert.deepEqual(rows,[{"u":0,"v":3,"variables":2,"contexts":262144,"checked":1048576,"survivors":69028,"histogram":{"0":221796,"1":20480,"2":14852,"3":1220,"4":3796}},{"u":0,"v":4,"variables":3,"contexts":131072,"checked":1048576,"survivors":69028,"histogram":{"0":110356,"1":5126,"2":5784,"4":4676,"5":2470,"8":2660}},{"u":1,"v":4,"variables":2,"contexts":262144,"checked":1048576,"survivors":69028,"histogram":{"0":223840,"1":16236,"2":17352,"3":776,"4":3940}}]);
console.log(JSON.stringify(rows));
