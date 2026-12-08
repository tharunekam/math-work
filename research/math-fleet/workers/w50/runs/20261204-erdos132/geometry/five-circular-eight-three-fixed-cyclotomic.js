'use strict';
const {rankThreeObservers}=require('./five-circular-eight-three-observers.js');
const {charFiber}=require('./five-circular-eight-three-character-fibers.js');
const {splitPrime}=require('./five-circular-splitting-prime.js');
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
function coreOrbits(n){const h=x=>Math.min((x%n+n)%n,(n-x%n)%n),valid=new Map(),units=[];for(let t=1;t<n;t++)if(gcd(t,n)===1)units.push(t);
 for(let i=1;2*i<n;i++)for(let j=i+1;2*j<n;j++)if(gcd(gcd(i,j),n)===1&&new Set([2*i,2*j,i+j,i-j].map(h)).size===4)valid.set(i*n+j,[i,j]);const visited=new Set(),out=[];
 for(const [key,[i,j]] of valid){if(visited.has(key))continue;const own=new Set();for(const t of units)for(const shift of n%2?[0]:[0,n/2]){const a=h(i*t+shift),b=h(j*t+shift),k=Math.min(a,b)*n+Math.max(a,b);if(valid.has(k)){own.add(k);visited.add(k);}}out.push([...own].sort((a,b)=>a-b).map(k=>valid.get(k)));}return out;}
function fixedGrade(n,at=65501){const K=rankThreeObservers(),G=splitPrime(n,at),orbits=coreOrbits(n),result=[];for(const group of orbits){const A=charFiber(K,[0,0,n],1,37,group[0],G);if(!A.good)throw Error('invalid eight-hue symbolic chart');const wild=[],parts=[],seen=[];for(const [id,word] of K.records.entries()){const r=A.projected(word);if(r.wild){wild.push(id);continue;}if(!r.mask.length)continue;let p=G.mon(G.pd(r.mask,G.pg(r.mask,r.mask.slice(1).map((c,j)=>G.modp(c*(j+1)))))[0]);seen.push({id,mask:p});
 for(let j=0,m=parts.length;j<m&&p.length>1;j++){const s=parts[j],g=G.pg(s.p,p);if(g.length<=1)continue;const q=G.mon(G.pd(s.p,g)[0]);if(q.length>1){s.p=q;parts.push({p:g,ids:[...s.ids,id]});}else s.ids.push(id);p=G.mon(G.pd(p,g)[0]);}if(p.length>1)parts.push({p,ids:[id]});}result.push({orbit:group,wild,nonempty:seen,concurrent:parts.filter(z=>z.ids.length+wild.length>=4)});}
 return {order:n,prime:G.prime,recordsPerCore:K.records.length,orbits:result};}
module.exports={coreOrbits,fixedGrade};
if(require.main===module)console.log(JSON.stringify(fixedGrade(Number(process.argv[2]))));