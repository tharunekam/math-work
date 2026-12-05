// Node.js, deterministic exact integer rectangular lifting certificate.
const prime=(p)=>{for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true};
const gcdB=(a,b)=>{while(b){[a,b]=[b,a%b]}return a};
const lcm=(a,b)=>a/gcdB(a,b)*b;
const powers=n=>{let out=[];for(let i=2;i*i<=n;i++){let k=1;while(n%i===0){n/=i;k*=i;out.push(k)}}if(n>1)out.push(n);return out};
function peel(bound){
let data=new Map(),options=new Map();
for(let p=3;p<=bound;p+=2)if(prime(p)){
 let a=0,b=1,v=[];do{v.push(a);[a,b]=[b,(a+b)%p]}while(a!==0||b!==1);
 let T=v.length,S=T%2===0&&v[T/2]===0&&v[T/2+1]===p-1?T/2:T;
 let w=v.slice(0,S).map(x=>x*x%p);data.set(p,{v,w,T,S,cache:new Map()});
 for(let k of new Set([...powers(T),...powers(S)]))if(6%k!==0){if(!options.has(k))options.set(k,new Set());options.get(k).add(p)}
}
const rem=new Set(data.keys()),groups=[];
function peak(v,p,g){let best=0,counts=new Int32Array(p),seen=new Int32Array(p);for(let a=0;a<g;a++)for(let i=a;i<v.length;i+=g){let x=v[i];if(seen[x]!==a+1){seen[x]=a+1;counts[x]=0}best=Math.max(best,++counts[x])}return best}
function get(p,g,h,refine){let {v,w,T,S,cache}=data.get(p),key=`${g},${h},${refine}`;if(cache.has(key))return cache.get(key);let d=T/g,e=S/h,upper=Math.min(peak(v,p,g)*e,peak(w,p,h)*d);if(refine&&upper>1){let best=0,stamp=0,c=new Int32Array(p),m=new Int32Array(p);outer:for(let a=0;a<g;a++)for(let b=0;b<h;b++){stamp++;for(let i=a;i<T;i+=g)for(let j=b;j<S;j+=h){let x=(v[i]+w[j])%p;if(m[x]!==stamp){m[x]=stamp;c[x]=0}best=Math.max(best,++c[x]);if(best===upper)break outer}}upper=best}cache.set(key,upper);return upper}
function total(rows){let a=0n,b=1n;for(let [p,g,h,d,e,m] of rows){let den=BigInt(d*e);a=a*den+BigInt(m)*b;b*=den;let k=gcdB(a,b);a/=k;b/=k}return [a,b]}
while(true){
 let opts=[...options].map(([k,set])=>[k,[...set].filter(p=>rem.has(p))]).filter(x=>x[1].length).sort((a,b)=>Math.max(...b[1])-Math.max(...a[1])||a[1].length-b[1].length||a[0]-b[0]);
 let found=false;
 for(let [k,cut] of opts){
 let cs=new Set(cut),L=6n,M=6n;for(let p of rem)if(!cs.has(p)){let {T,S}=data.get(p);L=lcm(L,BigInt(T));M=lcm(M,BigInt(S))}
 let rows=cut.map(p=>{let {T,S}=data.get(p),g=Number(gcdB(BigInt(T),L)),h=Number(gcdB(BigInt(S),M));return [p,g,h,T/g,S/h,get(p,g,h,false)]});
 let [a,b]=total(rows);
 if(a>=b)for(let row of [...rows].sort((x,y)=>y[3]*y[4]-x[3]*x[4])){let [p,g,h,d,e,m]=row;if(d*e<=1||data.get(p).T*data.get(p).S>50000000)continue;row[5]=get(p,g,h,true);[a,b]=total(rows);if(a<b)break}
 if(a<b){groups.push({key:k,rows,cost:`${a}/${b}`});for(let p of cut)rem.delete(p);found=true;break}
 }
 if(!found)break
}
return {bound,primes:data.size,groups,core:[...rem]};
}
function verify(packet){
const assert=(x,msg)=>{if(!x)throw Error(msg)};
let periods=new Map();
for(let p=3;p<=packet.bound;p+=2)if(prime(p)){
 let v=[],a=0,b=1;do{v.push(a);let z=(a+b)%p;a=b;b=z}while(a||b!==1);
 let w=v.map(x=>x*x%p),S=v.length;
 for(let d=1;d<=S/2;d++)if(S%d===0&&w.every((x,i)=>x===w[(i+d)%S])){S=d;break}
 periods.set(p,{v,w:w.slice(0,S),T:v.length,S});
}
assert(periods.size===packet.primes,"prime count");
let rem=new Set(periods.keys()),refined=0;
function maxFreq(v,g){
 let m=0;for(let a=0;a<g;a++){let count=new Map();for(let i=a;i<v.length;i+=g){let x=v[i],c=(count.get(x)||0)+1;count.set(x,c);if(c>m)m=c}}return m;
}
for(let group of packet.groups){
 let cut=new Set(group.rows.map(r=>r[0]));assert(cut.size===group.rows.length&&[...cut].every(p=>rem.has(p)),"bad cut");
 let L=6n,M=6n;for(let p of rem)if(!cut.has(p)){let {T,S}=periods.get(p);L=lcm(L,BigInt(T));M=lcm(M,BigInt(S))}
 let num=0n,den=1n;
 for(let [p,g,h,d,e,m] of group.rows){
 let {T,S,v,w}=periods.get(p);
 assert(g===Number(gcdB(L,BigInt(T)))&&h===Number(gcdB(M,BigInt(S)))&&g*d===T&&h*e===S,"period mismatch");
 if(Math.min(maxFreq(v,g)*e,maxFreq(w,h)*d)>m){
  refined++;
  for(let b=0;b<h;b++)for(let a=0;a<g;a++){
   let count=new Map();for(let j=b;j<S;j+=h)for(let i=a;i<T;i+=g){let x=(w[j]+v[i])%p;let z=(count.get(x)||0)+1;assert(z<=m,`bad fiber ${p}`);count.set(x,z)}
  }
 }
 let k=BigInt(d*e);num=num*k+BigInt(m)*den;den*=k;let c=gcdB(num,den);num/=c;den/=c;
 }
 assert(num<den&&`${num}/${den}`===group.cost,"cost");
 for(let p of cut)rem.delete(p);
}
assert(JSON.stringify([...rem])===JSON.stringify(packet.core),"core mismatch");
return {bound:packet.bound,primes:packet.primes,groups:packet.groups.length,core:rem.size,independently_recomputed_pair_bounds:refined};
}
const fs=require('node:fs');
if(process.argv[2]==='--verify'){console.log(JSON.stringify(verify(JSON.parse(fs.readFileSync(process.argv[3],'utf8')))));}else{const p=peel(Number(process.argv[2]||2200));console.log(JSON.stringify(p));}
