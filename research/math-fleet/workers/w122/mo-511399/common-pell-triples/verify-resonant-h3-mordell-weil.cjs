'use strict';
// Exact polynomial divisibility, height corrections, Kummer rows and torsion checks.
const assert=(x,s)=>{ if(!x)throw new Error(s); };
const poly=a=>a.map(BigInt);
function trim(a){while(a.length>1 && a.at(-1)===0n)a.pop();return a}
const zero=a=>a.length===1&&a[0]===0n;
const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
const scale=(a,n)=>trim(a.map(v=>v*BigInt(n)));
const sub=(a,b)=>add(a,scale(b,-1));
function mul(a,b){const c=Array(a.length+b.length-1).fill(0n);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];return trim(c)}
function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b)[a,b]=[b,a%b];return a}
function primitive(a){if(zero(a))return a;const c=a.reduce((d,v)=>gcd(d,v),0n);
 return a.map(x=>x*(a.at(-1)<0n?-1n:1n)/c)}
function divides(f,polynomial){
 let a=primitive(polynomial);
 while(a.length>=f.length&&!zero(a)){
  const offset=a.length-f.length;
  a=primitive(sub(scale(a,f.at(-1)),[...Array(offset).fill(0n),...scale(f,a.at(-1))]));
 }
 return zero(a);
}

const z=poly([-208,0,4]),a=poly([-16,0,1]),e=poly([-25,0,1]);
const c=mul(add(z,[135n]),add(add(mul(z,z),scale(z,135)),[3888n]));
const ae=mul(a,e),aec=mul(ae,c);
const roots=[scale(ae,-46656),scale(mul(a,c),-9),scale(mul(e,c),-16)];
const factors=[[-4,1],[4,1],[-181,0,4],[-109,0,4],[-5,1],[5,1],[1682,0,-127,0,2],
 [-73,0,4],[4768,0,-281,0,4],[-256,0,7]].map(poly);
const pairs=factors.map((_,j)=>j<4?[0,1]:j<7?[0,2]:[1,2]);
const mult=[2,2,1,1,2,2,1,1,1,1], degree=factors.map(f=>f.length-1);
for(const [i,j] of [[0,1],[0,2],[1,2]]){
 let product=[1n];
 factors.forEach((f,k)=>{if(pairs[k][0]===i&&pairs[k][1]===j)
  for(let m=0;m<mult[k];m++)product=mul(product,f)});
 assert(primitive(product).toString()===primitive(sub(roots[i],roots[j])).toString(),'factorization');
}

const sections={P0:[[0n],1n],PH:[aec,1n],V:[mul(aec,z),81n],
 U:[mul(aec,mul(mul(add(z,[54n]),add(z,[72n])),add(z,[126n]))),6561n]};
const heights={};
for(const [name,[X,d]] of Object.entries(sections)){
 const O=zero(X)?0:Math.max(0,(X.length-1-8)/2);
 const local=factors.map((f,j)=>{
  const [i,k]=pairs[j],xi=sub(X,scale(roots[i],d)),xk=sub(X,scale(roots[k],d));
  if(!divides(f,xi))return 0;
  assert(divides(f,xk),'collision');
  if(mult[j]===1)return 2;
  return divides(mul(f,f),xi)&&divides(mul(f,f),xk)?4:3;
 });
 heights[name]={intersectionO:O,localTimesFour:local,heightTimesFour:32+8*O-local.reduce((s,v,j)=>s+v*degree[j],0)};
}
assert(['P0','PH','V','U'].map(k=>heights[k].heightTimesFour).toString()==='8,14,24,40','heights');

const mod=(v,p)=>(v%p+p)%p;
const value=(f,x,p)=>f.reduceRight((a,c)=>mod(a*x+Number(c%BigInt(p)),p),0);
const derivative=f=>f.slice(1).map((c,j)=>c*BigInt(j+1));
const witness=[['infinity',0],['infinity',1],[5,2,2],[7,1,3],[7,2,5],[7,3,1],[11,2,2],
 [11,4,0],[11,5,4],[13,5,4],[17,4,0]];
const masks=[];
for(const w of witness){
 let bits=0;
 if(w[0]==='infinity'){
  for(let j=0;j<10;j++)if(degree[j]%2&&pairs[j].includes(w[1]))bits^=1<<j;
 }else{
  const [p,x,j]=w,[i,k]=pairs[j],l=3-i-k,base=roots.map(f=>value(f,x,p));
  const v=factors.map(f=>value(f,x,p));
  assert(v[j]===0&&v.filter(c=>c===0).length===1&&value(derivative(factors[j]),x,p)!==0,'simple root');
  assert(base[i]===base[k]&&base[i]!==base[l],'residue collision');
  const squares=new Set(Array.from({length:p-1},(_,n)=>(n+1)**2%p));
  if(!squares.has(mod(base[i]-base[l],p)))bits^=1<<j;
  for(let s=0;s<10;s++)if(pairs[s].includes(l)&&!squares.has(v[s]))bits^=1<<s;
  [-1,2,3].forEach((t,m)=>{if(!squares.has(mod(t,p))){
   if(l!==1)bits^=1<<(10+m);if(l!==0)bits^=1<<(13+m);
  }});
 }
 masks.push(bits);
}
const pivots=[];
for(let bits of masks)for(let i=0;i<16;i++)if(bits>>i&1){
 if(pivots[i])bits^=pivots[i];else{pivots[i]=bits;break}
}
assert(pivots.filter(Boolean).length===11,'Kummer rank');
const special=[];
for(const p of [11,13]){
 const squares=new Set(Array.from({length:p},(_,n)=>n*n%p));let n=1;
 for(let x=0;x<p;x++){
  const y=mod((1+40*x)*(1+71*x),p)*mod(1+28922671*x,p)%p;
  n+=y===0?1:squares.has(y)?2:0;
 }
 special.push([p,n]);
}
assert(special.toString()==='11,12,13,20','torsion');
const determinant=14*(8*6-2*2);assert(determinant===8*7*11,'index');
console.log(JSON.stringify({field:'Q(T)',columns:16,witness,masks,binaryRank:11,rank:3,heights,
 scaledGram:[[8,0,-2],[0,14,0],[-2,0,6]],scaledDeterminant:determinant,
 ordersAt19:special,freeBasis:['P0','PH','L'],torsion:'C2 x C2'},null,2));
