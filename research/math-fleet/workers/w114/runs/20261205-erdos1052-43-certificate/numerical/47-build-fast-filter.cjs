"use strict";
const fs=require("node:fs"),{fullProfile}=require("./47-composite-profile.cjs");
const gcd=(a,b)=>{while(b){const t=a%b;a=b;b=t;}return a;};
function primes(limit){
 const composite=new Uint8Array(limit+1),out=[];
 for(let p=2;p<=limit;++p)if(!composite[p]){out.push(p);if(p*p<=limit)for(let i=p*p;i<=limit;i+=p)composite[i]=1;}
 return out;
}
function factor(qv,ps){
 const q=BigInt(qv);
 if(q<=BigInt(Number.MAX_SAFE_INTEGER)){
  const x=Number(q);
  for(const p of ps){if(p*p>x)return 0;if(x%p===0)return p;}
 }else for(const p of ps)if(q%BigInt(p)===0n)return p;
 return 0;
}
function build(items){
 const hard=[...[...items].filter(([q,t])=>t.k===2),...[...items].filter(([q,t])=>t.k===3)].sort((a,b)=>b[1].n-a[1].n);
 const ps=primes(1100000),bins=Array.from({length:251},()=>new Set());
 for(const [q,t] of hard.slice(0,3000)){const f=factor(q,ps);if(f)bins[Number(q%251n)].add(f);}
 const product=bins.map(set=>[...set].reduce((p,f)=>p*BigInt(f),1n));
 const moduli=[32611,32423],filters=moduli.map(p=>Array(Math.ceil(p/128)).fill(0n));
 for(const [q] of hard)if(gcd(q,product[Number(q%251n)])===1n){
  moduli.forEach((p,j)=>{const k=Number(q%BigInt(p));filters[j][k>>7]|=1n<<BigInt(k&127);});
 }
 return {bucket:251,product:product.map(x=>x.toString(16)),m0:moduli[0],m1:moduli[1],wordbits:128,filter0:filters[0].map(x=>x.toString(16)),filter1:filters[1].map(x=>x.toString(16))};
}
function audit(items,table) {
 const small=[3n,5n,7n,11n,13n],P=primes(499).filter(p=>p!==2).reduce((a,p)=>a*BigInt(p),1n);
 const prod=table.product.map(x=>P*BigInt("0x"+x)),filters=[table.filter0,table.filter1].map(a=>a.map(x=>BigInt("0x"+x))),mods=[table.m0,table.m1];
 const counts={wheel:0,proper_gcd:0,same_gcd_fallback:0,bloom_absent:0,bloom_composite:0,bloom_possible:0,
   old_fermat_powers:0,new_fermat_powers:0,class_differences:0,unique_values:items.size};
 for(const [q,t] of items){
  const composite=[0,2,3,5].includes(t.k),powers=t.k===2?1:[3,4].includes(t.k)?2:0;
  let result;
  counts.old_fermat_powers+=t.n*powers;
  if(q>13n && small.some(p=>q%p===0n)){result=true;counts.wheel+=t.n;}
  else {
   const g=gcd(q,prod[Number(q%251n)]);
   if(g>1n&&g<q){result=true;counts.proper_gcd+=t.n;}
   else if(q<=1n||g===q){result=composite;counts.same_gcd_fallback+=t.n;counts.new_fermat_powers+=t.n*powers;}
   else {
    const keep=mods.every((p,j)=>{const k=Number(q%BigInt(p));return (filters[j][k>>7]&(1n<<BigInt(k&127)))!==0n;});
    if(!keep){result=false;counts.bloom_absent+=t.n;}
    else {result=composite;counts[composite?"bloom_composite":"bloom_possible"]+=t.n;counts.new_fermat_powers+=t.n*powers;}
   }
  }
  if(result!==composite)counts.class_differences+=t.n;
 }
 return counts;
}
module.exports={build,audit};
if(require.main===module){
 const [packetPath,out]=process.argv.slice(2),p=JSON.parse(fs.readFileSync(packetPath)),{items}=fullProfile(p);
 const table=build(items),report=audit(items,table);fs.writeFileSync(out,JSON.stringify({table,report})+"\n");
 console.log(JSON.stringify(report));if(report.class_differences)process.exitCode=2;
}
