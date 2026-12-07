function scan(exponentMax,primes) {
 const ps=primes.map(BigInt), power=ps.map(p=>Array.from({length:exponentMax+1},(_,e)=>p**BigInt(e)));
 const cubes=power.map(a=>a.map(x=>x*x*x)), primeCubes=ps.map(x=>x*x*x);
 let total=0;
 function enumerate(visit){
 function rec(k,a,b,ac,bc,absent){
   if(k===ps.length){
    if(a>=b)return;
    let d=bc-ac,s=1n;
    for(let j=0;j<ps.length;j++)if(absent>>j&1)while(d%primeCubes[j]===0n){d/=primeCubes[j];s*=ps[j];}
    visit(d,a,b,s);return;
   }
   rec(k+1,a,b,ac,bc,absent|(1<<k));
   for(let e=1;e<=exponentMax;e++){
     const f=power[k][e],fc=cubes[k][e];
     rec(k+1,a*f,b,ac*fc,bc,absent);
     rec(k+1,a,b*f,ac,bc*fc,absent);
   }
 }rec(0,1n,1n,1n,1n,0);}
 const bits=1<<25,seen=new Uint32Array(bits/32),rep=new Uint32Array(bits/32);
 const hash=x=>Number(x%1000000007n)%bits;
 const seen2=new Uint32Array(bits/32),rep2=new Uint32Array(bits/32),hash2=x=>Number(x%1000000009n)%bits;
 enumerate(d=>{total++;const h=hash(d),k=h>>>5,b=1<<(h%32);if(seen[k]&b)rep[k]|=b;seen[k]|=b;const w=hash2(d),j=w>>>5,m=1<<(w%32);if(seen2[j]&m)rep2[j]|=m;seen2[j]|=m;});
 const groups=new Map;
 enumerate((d,a,b,s)=>{const h=hash(d);if((rep[h>>>5]&(1<<(h%32)))===0)return;
 const w=hash2(d);if((rep2[w>>>5]&(1<<(w%32)))===0)return;
 if(!groups.has(d))groups.set(d,[]);groups.get(d).push([a,b,s].map(String));});
 const multi=[...groups].filter(([d,rows])=>rows.length>1).sort(([a],[b])=>a<b?-1:a>b?1:0).map(([core,pairs])=>({core:String(core),pairs}));
 return {primes,exponentMax,primitive_pairs:total,repeated:multi,three:multi.filter(r=>r.pairs.length>=3).length};
}
const primes=[2,3,5,7,11,13,17];
const scans=[];
for(let i=0;i<primes.length;i++)for(let j=i+1;j<primes.length;j++)for(let k=j+1;k<primes.length;k++)
  scans.push(scan(64,[primes[i],primes[j],primes[k]]));
console.log(JSON.stringify(scans,null,2));
