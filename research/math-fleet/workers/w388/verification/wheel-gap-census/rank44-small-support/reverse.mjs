function reverseShort(a,finiteRows,budget) {
const primes=[],initial=[3,5,7,11,13,17,19],W=307;
for(let q=23;q<307;q+=2){let prime=true;for(let i=3;i*i<=q;i+=2)if(q%i===0)prime=false;if(prime)primes.push(q);}
const checks=initial.map(()=>[]),survivors=[];
for(let i=1;i<=W;i++){const ix=initial.map(q=>(a+i)%q).reduce((z,r,j)=>{if(r===0)z.push(j);return z;},[]);if(!ix.length)survivors.push(i);if(ix.length===1)checks[ix[0]].push(i);}
if(checks.some(x=>x.length<2))return [0,1];let n=0;
function visit(s,i,b,h,protect){++n;if(n>budget)return -1;if(s.length<=b)return 1;if(h===0||i>=primes.length)return 0;
let first=null,others=Array(h).fill(1);
for(let j=i;j<primes.length;j++){const q=primes[j],bins=new Uint16Array(q);let mx=0;for(const x of s){let c=++bins[x%q];if(c>mx)mx=c;}if(j===i)first=bins;else others.push(mx);}
others.sort((a,b)=>b-a);let bound=b-h;for(let k=0;k<h-1;k++)bound+=others[k];
if(s.length>bound+Math.max(others[h-1],...first))return 0;
const p=primes[i];for(let r=p-1;r>=0;r--){if(first[r]<2||bound+first[r]<s.length)continue;let pr=[],valid=true;for(const need of protect){const leftover=need.filter(x=>x%p!==r);if(leftover.length<2){valid=false;break;}pr.push(leftover);}if(!valid)continue;let active=[],next=[];for(const x of s)(x%p===r?active:next).push(x);pr.push(active);const v=visit(next,i+1,b-1,h-1,pr);if(v)return v;}
if(p!==23&&s.length<=bound+others[h-1])return visit(s,i+1,b,h,protect);
return 0;}
return [visit(survivors,0,36,finiteRows,checks),n];}

for(const a of process.argv.slice(2))console.log(a,reverseShort(Number(a),31,120000));
