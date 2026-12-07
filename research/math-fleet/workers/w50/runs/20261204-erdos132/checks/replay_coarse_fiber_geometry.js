// Exact integer replay of the coarse-light and four-site tests.
const primes=[3,7,11];
const choose2=n=>n*(n-1)/2;
const mod=(x,p)=>((x%p)+p)%p;
const sq=(a,b)=>(a[0]-b[0])**2+(a[1]-b[1])**2;
let stats={configurations:0,primeChecks:0,jointChecks:0,fourSiteCertificates:0,jointStrictImprovements:0,failures:0};
function test(A){
 const n=A.length,ds=[],hist=new Map();
 for(let i=0;i<n;i++)for(let j=0;j<i;j++){
  let d=sq(A[i],A[j]);ds.push(d);hist.set(d,(hist.get(d)||0)+1);
 }
 const R=[...hist.values()].filter(v=>v<=n).length;
 let maxSingle=0;
 for(const p of primes){
  const cells=new Map(), counts=new Map();
  for(const a of A){const k=mod(a[0],p)+','+mod(a[1],p);cells.set(k,(cells.get(k)||0)+1);}
  for(const d of ds){let k=mod(d,p);counts.set(k,(counts.get(k)||0)+1);}
  const C=[...cells.values()].reduce((s,k)=>s+choose2(k),0);
  if(C!==(counts.get(0)||0))throw Error('anisotropy');
  let L=[...counts.values()].filter(k=>k<=n).length;
  if(L>R)throw Error('light count');
  maxSingle=Math.max(maxSingle,L);
  if(C<=n&&Math.max(...cells.values())>=4){
   stats.fourSiteCertificates++;if(R<2)throw Error('four sites');
  }
  stats.primeChecks++;
 }
 const joint=new Map();
 for(const d of ds){const k=primes.map(p=>mod(d,p)).join(',');joint.set(k,(joint.get(k)||0)+1);}
 const L=[...joint.values()].filter(k=>k<=n).length;
 if(L>R||L<maxSingle)throw Error('joint refinement');
 if(L>maxSingle)stats.jointStrictImprovements++;
 stats.jointChecks++;stats.configurations++;
}
for(let mask=0;mask<65536;mask++){
 const a=[];for(let i=0;i<16;i++)if(mask&(1<<i))a.push([i%4,i>>2]);
 if(a.length>=2)test(a);
}
let seed=132;const rand=n=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed%n};
for(let k=0;k<12000;k++){
 let a=[],seen=new Set(),n=5+rand(16),p=primes[rand(3)];
 while(a.length<n){let j=a.length;let x=j<4?p*(rand(11)-5):rand(41)-20,y=j<4?p*(rand(11)-5):rand(41)-20;let s=x+','+y;if(!seen.has(s)){seen.add(s);a.push([x,y]);}}
 test(a);
}
console.log(JSON.stringify(stats,null,2));
