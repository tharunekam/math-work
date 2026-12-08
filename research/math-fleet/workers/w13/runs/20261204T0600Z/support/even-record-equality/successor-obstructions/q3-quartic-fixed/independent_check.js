const W=360360,T=720720,M0=1441440,Q=[17,19,31,37,41],names=['70l','10l*2^l','10l*5^l','10l^(l+1)'];
const prod=a=>a.reduce((s,x)=>s*x,1),M=M0*prod(Q),cut=18429;
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a}
function pow(a,b,m){let r=1;a%=m;for(;b;b=Math.floor(b/2),a=a*a%m)if(b%2)r=r*a%m;return r}
function f(k,a,t,m){let z=({8:4,9:6,5:4,7:6,11:10,13:12})[m]??(m-1),e=2*z+(t-1+z)%z,l=2*z+t%z;let b=k===0?70*a:k===1?10*a*pow(2,l,m):k===2?10*a*pow(5,l,m):10*pow(a,l+1,m);return (3*pow(b,e,m)+2*pow(a,4,m)-2+m)%m}
const mods=[8,9,5,7,11,13],wheel=names.map(()=>new Map());
// Independent CRT component count: combine modulo 720 with 7,11,13 separately.
for(let t=1;t<720;t++)if(gcd(t,720)===1)for(let k=0;k<4;k++){
 if(!mods.slice(0,3).every(m=>f(k,t,t,m)===0))continue;
 let w=1;for(let p of [7,11,13]){let n=0;for(let a=1;a<p;a++){
  // p-1 divides 720 except 7,11,13 still all divide 720.
  if(f(k,a,t,p)===0)n++;
 }w*=n}if(w)wheel[k].set(t,w);
}
function tau(n){let c=1;for(let p of [2,3,5,7,11,13]){let e=0;while(n%p===0){n/=p;e++}c*=e+1}if(n!==1)throw Error('factor');return c}
const v0=Array.from({length:cut+1},(_,j)=>j?2*tau(gcd(j,M0)):0);
// Direct baseline rejection followed by explicit per-shift candidate filtering.
const memo=new Map();function get(cell){let key=cell.join(',');if(memo.has(key))return memo.get(key);let rules=[];for(let j=1;j<=cut;j++){
 let v=v0[j];for(let i=0;i<3;i++)if(j%Q[i]===cell[i])v*=2;
 if(v>j+2){memo.set(key,null);return null}
 if(4*v>j+2)rules.push([j%37,j%41,v*2>j+2]);
}memo.set(key,rules);return rules}
const count=(arr)=>{let c=new Map;for(let a of arr)c.set(a,(c.get(a)||0)+1);return c};
let results={};for(let k=0;k<4;k++){
 let r={wheel:[...wheel[k].values()].reduce((a,b)=>a+b,0)/2,base_rows:0,base_pass:0,base_weight:0,base_pweight:0,full_rows:0,full_pass:0,full_weight:0,full_pweight:0};let bc=new Set,bpc=new Set,fpc=new Set,tcounts={};
 for(let [t,w] of wheel[k]){
  let ar=Q.map(p=>count(Array.from({length:p-1},(_,i)=>f(k,i+1,t,p))));r.base_rows+=8640;r.base_weight+=8640*w;r.full_rows+=8640*1440;r.full_weight+=8640*1440*w;
  for(let [a,na] of ar[0])for(let [b,nb] of ar[1])for(let [c,nc] of ar[2]){
   let cell=[a,b,c],key=cell.join(','),weight=na*nb*nc;bc.add(key);let rules=get(cell);if(rules===null)continue;
   bpc.add(key);r.base_pass+=weight;r.base_pweight+=weight*w;
   for(let [d,nd] of ar[3])for(let [e,ne] of ar[4]){
    if(rules.some(([x,y,s])=>s?(d===x||e===y):(d===x&&e===y)))continue;
    let z=weight*nd*ne;r.full_pass+=z;r.full_pweight+=z*w;tcounts[t]=(tcounts[t]||0)+z;fpc.add([...cell,d,e].join(','));
   }
  }
 }
 Object.assign(r,{base_cells:bc.size,base_pass_cells:bpc.size,full_pass_cells:fpc.size,surviving17:[...new Set([...fpc].map(x=>+x.split(',')[0]))].sort((a,b)=>a-b),allowed_t:Object.keys(tcounts).map(Number),all_t:[...wheel[k].keys()],t_counts:tcounts});results[names[k]]=r;
}
const special=Object.fromEntries(Q.map(l=>[l,names.filter((_,k)=>mods.every(m=>f(k,l,l,m)===0))]));
function canon(o){if(Array.isArray(o))return o.map(canon);if(o&&typeof o==='object')return Object.fromEntries(Object.keys(o).sort().map(k=>[k,canon(o[k])]));return o}
// Node integer keys order differs from lexicographic JSON key order, so compare parsed objects.
console.log(JSON.stringify(canon({M,cutoff:cut,period:T*prod(Q),special,results})));
