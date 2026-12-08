// Exact BigInt research-only experiment; run with node.
console.log(JSON.stringify((function experiment(){
const assert=(b,s)=>{if(!b)throw Error(s)};
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], N=([a,b])=>a*a+b*b;
const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const prime=x=>{for(let d=2;d*d<=x;d++)if(x%d===0)return false;return x>=2};
const block=(start,m)=>{let out=[];for(let p=start;out.length<m;p++){if(p%4!==1||!prime(p))continue;let x=1;while(x*x<p){let y=Math.sqrt(p-x*x);if(Number.isInteger(y)){if(x%2===0)[x,y]=[y,x];out.push([BigInt(p),BigInt(x),BigInt(y)]);break}x++}}return out};
const choose=(m,t)=>{let a=[];function f(s,k,v){if(k===0){a.push(v);return}for(let i=s;i<=m-k;i++)f(i+1,k-1,[...v,i])}f(0,t,[]);return a};
const configs=[
{starts:[17],ms:[5],ts:[1],cap:1000},
{starts:[17,1009],ms:[3,3],ts:[1,1],cap:1000},
{starts:[29,2003,20011],ms:[3,4,3],ts:[1,1,1],cap:1000},
{starts:[17,1009,10007],ms:[4,4,4],ts:[1,1,1],cap:1000},
{starts:[17,1009,10007,100003],ms:[3,3,3,3],ts:[1,1,1,1],cap:256},
{starts:[17,1009],ms:[5,5],ts:[2,2],cap:128},
{starts:[29,1009,10007],ms:[6,5,4],ts:[2,1,1],cap:192}
];
let out=[];
for(const [ci,c] of configs.entries()){
const blocks=c.starts.map((s,j)=>block(s,c.ms[j]));
const flat=blocks.flat();
let words=[{z:[1n,0n],support:[],norm:1n,factors:[]}];
for(let j=0;j<blocks.length;j++){
let B=blocks[j],opts=[];
for(let supp of choose(B.length,c.ts[j]))for(let mask=0;mask<(1<<supp.length);mask++){
let f=B.map(([p,x,y],i)=>supp.includes(i)?[x,((mask>>supp.indexOf(i))&1)?-y:y]:[p*p,0n]);
let z=f.reduce(mul,[1n,0n]),norm=B.reduce((s,[p],i)=>s*(supp.includes(i)?p:p**4n),1n);
assert(N(z)===norm,"word norm");
opts.push({z,supp,norm,f});
}
words=words.flatMap(w=>opts.map(o=>({z:mul(w.z,o.z),support:[...w.support,o.supp],norm:w.norm*o.norm,factors:[...w.factors,...o.f]})));
}
const sample=(w,seed)=>{let a=w.slice();let s=seed;for(let i=a.length-1;i>0;i--){s=(Math.imul(s,1664525)+1013904223)>>>0;let j=s%(i+1);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,c.cap)};
const A=sample(words,110+ci), B=sample(words,910+ci).map(w=>({...w,z:[-w.z[1],w.z[0]]}));
const n=A.length;assert(n===B.length,"balance");
const key=z=>z.join(",");
assert(new Set(A.map(w=>key(w.z))).size===n&&new Set(B.map(w=>key(w.z))).size===n,"distinct");
assert(new Set([...A,...B].map(w=>key(w.z))).size===2*n,"disjoint");
// Independent reconstruction: expand integer polynomial in i, then evaluate by exponent mod 4.
function reconstruct(w,rotate){let coeff=[1n];for(let [x,y] of w.factors){let q=Array(coeff.length+1).fill(0n);for(let k=0;k<coeff.length;k++){q[k]+=coeff[k]*x;q[k+1]+=coeff[k]*y}coeff=q}let z=[0n,0n];for(let k=0;k<coeff.length;k++){let h=(k+(rotate?1:0))%4;z[h%2]+=(h<2?1n:-1n)*coeff[k]}return z}
for(let a of A)assert(key(reconstruct(a,false))===key(a.z),"independent A");
for(let b of B)assert(key(reconstruct(b,true))===key(b.z),"independent B");
let P=new Set(),G=0n,checks=0,covered=0,collisions=0,maxFiber=0,minPinned=n,maxProjectionLower=0,oldCounterexample=null;
for(let a of A){
let fibers=new Map(),groups=new Map();
for(let b of B){
let [ax,ay]=a.z,[bx,by]=b.z;
let d=(ax-bx)**2n+(ay-by)**2n;
assert(d===a.norm+b.norm-2n*(ax*bx+ay*by)&&d>0n,"independent distance");
P.add(d);G=gcd(G,d);
let projection=[],full=b.support.map(s=>s.join(",")).join(";");
for(let j=0;j<blocks.length;j++){
let pj=[],loss=0;
for(let i=0;i<blocks[j].length;i++){
let [p]=blocks[j][i],oa=a.support[j].includes(i),ob=b.support[j].includes(i);
if(!oa||!ob){assert(d%p===0n,"prime coverage");covered++}
else if(d%p!==0n)loss++;
if(!oa){assert((d%(p*p)===0n)===!ob,"outside-pin recovery");if(ob)pj.push(i);checks++}
}assert(loss<=c.ts[j],"loss cap");projection.push(pj.join(","))
}
let pr=projection.join(";"),f=fibers.get(d);
if(f){assert(f.pr===pr,"projection collision");collisions++;f.count++;let k=f.supports.get(full)||0;f.supports.set(full,k+1);assert(k<2,"circle fiber");maxFiber=Math.max(maxFiber,f.count);}
else fibers.set(d,{pr,count:1,supports:new Map([[full,1]])});
if(!groups.has(pr))groups.set(pr,new Map());let g=groups.get(pr);g.set(full,(g.get(full)||0)+1);
}
let bound=0;for(let g of groups.values())bound+=Math.ceil(Math.max(...g.values())/2);
assert(fibers.size>=bound,"projection lower bound");
if(c.ts.every(t=>t===1))assert(fibers.size>=Math.ceil(n/2)&&maxFiber<=2,"single omission");
minPinned=Math.min(minPinned,fibers.size);maxProjectionLower=Math.max(maxProjectionLower,bound);
}
let Q=flat.reduce((s,[p])=>s*p*p,1n),H=[...A,...B].reduce((s,w)=>w.norm>s?w.norm:s,0n),ratioPower=0;
while(H*10n**BigInt(2*(ratioPower+1))<Q*Q)ratioPower++;
let commonBlockPrimes=flat.filter(([p])=>G%p===0n).map(([p])=>Number(p));
out.push({case:ci+1,blocks:blocks.map(b=>b.map(([p])=>Number(p))),omissions:c.ts,n,pairs:n*n,K:P.size,rawGcd:G.toString(),commonBlockPrimes,checks,covered,collisions,maxFiber:Math.max(1,maxFiber),minPinned,maxProjectionLower,heightOverPrimeSquarePeriodStrictPower:ratioPower});
}
// Counterexample to using exponent one on fully included primes: 5 and 2+i have norm difference 10, need actual v>=2 witness 5-(?).
// Search exact p=5, pin divisible by p, b divisible by exactly one split prime to exponent one.
let failures=[];
for(let p of [5n,13n,17n,29n]){
let found=false;
for(let x=-20n;x<=20n&&!found;x++)for(let y=-20n;y<=20n&&!found;y++){
let b=[x,y],nb=N(b);if(nb===0n||nb%p!==0n||nb%(p*p)===0n)continue;
for(let u=-3n;u<=3n&&!found;u++)for(let v=-3n;v<=3n&&!found;v++){let a=[p*u,p*v],d=N([a[0]-x,a[1]-y]);if(d!==0n&&d%(p*p)===0n){failures.push({p:String(p),a:a.map(String),b:b.map(String),N_b:String(nb),distance:String(d)});found=true}}
}
assert(found,"old counterexample exists")
}
return {cases:out,exponentOneCounterexamples:failures};
})(),null,2));
