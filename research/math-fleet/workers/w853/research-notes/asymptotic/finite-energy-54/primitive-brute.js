"use strict";
const assert=require("node:assert/strict"),fs=require("node:fs"),path=require("node:path");
const dense=process.argv[3]==="dense",kNum=dense?13n:3n,kDen=dense?20n:5n;
const here=(process.argv[2]?path.resolve(process.argv[2]):__dirname),G=require(path.join(here,"primitive-gram")),A=require(path.join(here,dense?"primitive-assignment65":"primitive-assignment"));
const src=fs.readFileSync(path.join(here,"natural-schatten-tangents.js"),"utf8");
const trial=new Function(src.slice(src.indexOf("function approximate("),src.indexOf("const U="))+";return approximate(arguments[0]);");
const U=1000000n,Z=1000000000n;
function* permutations(a,i=0){if(i===a.length){yield a;return;}for(let j=i;j<a.length;j++){[a[i],a[j]]=[a[j],a[i]];yield*permutations(a,i+1);[a[i],a[j]]=[a[j],a[i]];}}
const rows=[];for(let n=4;n<=9;n++){
 const N=BigInt(n),h=trial(n),gram=G.gram(n);
 const costs=require(path.join(here,"energy-costs-capacity")).pricesForVariance(n,2),joint=require(path.join(here,"energy-costs-joint")).pricesForVariance(n,2);
 const local=dense?Array.from({length:n},(_,i)=>BigInt(701*i*i*(i%2?1:-1))):null, profiles=[Array(n).fill(0n),costs.a,joint.a];if(local)profiles.push(local);
 const shells=new Map();let count=0;
 for(const f of permutations(Array.from({length:n-1},(_,i)=>i+1))){
  const del=[0,...f.map((x,i)=>x-i-1)],L=del.reduce((r,z)=>r+z*z,0);
  if(!L||L>40)continue;const E=BigInt(L);
  if(!shells.has(L))shells.set(L,{tab:A.table(n,L,gram,local),max:Array(35*profiles.length).fill(-Infinity),basic:G.bound(n,L,gram),best:-Infinity});
  const z=shells.get(L),t=z.tab;let p=0,total=0,twice=0,charge=0;
  for(let d=1;d<n;d++){p+=del[d];total+=p;if(d<n-1){const x=gram.diagTwice[d]*p*p+L*gram.off[d]*p;twice+=x;charge+=Math.ceil(Number(kDen)*x/(2*Number(kNum)*n*n));}}
  assert(p===0&&2*total===L);z.best=Math.max(z.best,twice);
  const rs=h.map((a,i)=>h.reduce((s,b,j)=>s+a*b*BigInt(del[Math.abs(i-j)]),0n));const b2=rs.reduce((s,b)=>s+b*b,0n),bden=N**4n*Z**4n;
  assert(2n*U*b2<=BigInt(twice)*Z**4n);
  let varN=0n;for(let i=0;i<n;i++)for(let j=0;j<n;j++)varN+=(h[i]*h[j]*BigInt(del[Math.abs(i-j)]))**2n;
  const vrD=E*N*N*Z**4n,lo=Number(varN*U/vrD),hi=Number((varN*U+vrD-1n)/vrD),v=A.bounds(t,lo,hi);
  assert(!v.empty&&b2*v.b2[1]<=v.b2[0]*bden);
  for(const [kind,c] of profiles.entries()){
   const dot=del.reduce((s,x,i)=>s+2n*c[i]*BigInt(x),0n);
   if(kind)assert((dot-E*BigInt(v.gains[kind-1]))*kNum*bden>=kDen*N*N*U*b2);
   for(let j=0;j<t.shifts.length;j++){
    const s=t.shifts[j],w=s>=0?costs.w3:costs.w2;
    let value=charge-Number(dot);for(let i=1;i<n;i++)value+=Math.ceil(s*Number(w[i])/4)*del[i]**2;
    const k=kind*t.shifts.length+j;z.max[k]=Math.max(z.max[k],value);
   }
  }count++;
 }
 for(const v of shells.values()){assert.deepEqual(v.max,v.tab.values);assert(v.best===v.basic.twiceGramScore);}
 rows.push({n,energies:shells.size,permutations:count,exactPriceMaxima:35*profiles.length*shells.size});
}
console.log(JSON.stringify(rows,null,2));
