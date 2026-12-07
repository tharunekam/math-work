'use strict';
const {search}=require('./trie-bounded-period.cjs');
function mul(a,b) {
 const c=Array(a.length+b.length-1).fill(0n);
 for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
 return c;
}
function rational(patterns,codes) {
 let num=[1n],den=[1n];
 for(let w=2;w<=9;w++){
   const p=patterns[codes[w-2]],n=Array(w*(p.length-1)+1).fill(0n),d=Array(w*p.length+1).fill(0n);
   for(let j=0;j<p.length;j++)n[w*j]=BigInt(p[j]);d[0]=1n;d[d.length-1]=-1n;
   num=mul(num,n);den=mul(den,d);
 }
 return {num,den};
}
function equal(a,b,reflect=false) {
 const fl=p=>p.map((x,i)=>reflect&&i%2?-x:x);
 const p=mul(fl(a.num),b.den),q=mul(fl(a.den),b.num);
 return p.length===q.length && p.every((x,i)=>x===q[i]);
}
function classify(shards) {
 const maximum=Math.max(...shards.map(r=>r.high)),first=shards.filter(r=>r.high===maximum).map(r=>r.first);
 const winners=[];let patterns;
 for(const i of first){const r=search(6,maximum,i,i+1,maximum);patterns=r.patterns;winners.push(...r.elites);}
 const coverage=shards.reduce((s,r)=>s+(r.weightedSuccessfulPrefixes[maximum]||0),0);
 if(coverage!==winners.length)throw Error('maximum catalogue');
 const fs=winners.map(w=>rational(patterns,w.r)),classes=[];
 for(const [i,w]of winners.entries()){
   let c=classes.find(q=>equal(fs[q[0]],fs[i]));if(c)c.push(i);else classes.push([i]);
   const {num,den}=fs[i],v=[];
   for(let j=0;j<=maximum+1;j++){let z=num[j]||0n;for(let k=1;k<den.length&&k<=j;k++)z-=den[k]*v[j-k];v.push(z);}
   function coefficient(n,limit){let z=0n;for(let j=0;j<=limit;j++)z+=BigInt(w.host[j]==='+'?1:-1)*v[n-j];return z;}
   for(let n=0;n<=maximum;n++){const z=coefficient(n,n);if(z< -1n||z>1n)throw Error('nonflat witness');}
   const z=coefficient(maximum+1,maximum);w.forcedAtNext=[Number(z-1n),Number(z+1n)];
   if(w.forcedAtNext.some(x=>Math.abs(x)<=1))throw Error('possible extension');
 }
 const reflections=classes.map(c=>classes.findIndex(d=>equal(fs[c[0]],fs[d[0]],true)));
 return {maximum,patterns,winners,cofactorClasses:classes,reflectedClass:reflections};
}
module.exports={classify};
if(require.main===module){const fs=require('node:fs');console.log(JSON.stringify(classify(JSON.parse(fs.readFileSync(process.argv[2],'utf8'))),null,2));}
