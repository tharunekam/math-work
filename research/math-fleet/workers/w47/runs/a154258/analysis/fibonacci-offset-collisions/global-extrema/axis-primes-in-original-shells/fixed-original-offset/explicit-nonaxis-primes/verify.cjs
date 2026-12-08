function verifyActualPrime(record){
 const n=record.n,k=BigInt(record.k),m=BigInt(record.m),r=BigInt(record.r),p=BigInt(record.p);
 function assert(ok,label){if(!ok)throw Error(label)}
 function pow(a,b,q){let x=1n;for(const c of b.toString(2)){x=x*x%q;if(c==="1")x=x*a%q}return x}
 function gcd(x,y){while(y){let z=x%y;x=y;y=z}return x<0n?-x:x}
 assert(k>0n&&k%2n===1n&&k<2n**BigInt(n-3),"both Proth bounds");assert(m===k*2n**BigInt(n)+1n&&r===k*2n**BigInt(n-3)+1n,"Proth identities");
 for(const [q,a]of [[m,record.m_proth],[r,record.r_proth]])assert(pow(BigInt(a),(q-1n)/2n,q)===q-1n,"Proth congruence");
 assert(p===m*m-48n&&8n*r===m+7n&&(p-1n)%(8n*r)===0n&&(8n*r)**2n>p,"Pocklington factor");
 for(const [j,q]of [2n,r].entries()){let a=BigInt(record.pocklington_bases[j]);assert(pow(a,p-1n,p)===1n&&gcd(pow(a,(p-1n)/q,p)-1n,p)===1n,"Pocklington residue")}
 const f=[0n,1n];while(f.at(-1)<=m*m+12n)f.push(f.at(-1)+f.at(-2));
 const n0=m*m+11n;assert(f[3]+f[4]**2n===11n,"original");
 for(const [i,j]of record.witnesses)assert(i>1&&j>1&&(f[i]%2n||f[j]%2n)&&p+f[i]+f[j]**2n===n0,"real witness");
 const small=f.slice(2,19),S=new Set;for(const v of [small,small.map(a=>a*a)])for(let i=1;i<v.length;i++){if(v[i]-v[i-1]>48n)break;for(let j=0;j<i;j++)S.add(String(v[i]-v[j]))}assert(!S.has("48"),"nonaxis displacement");
 const all=new Set(["6","4","2","-24","-54"]);for(let i=2;i<f.length;i++){if(i%3===0&&m*m+2n-f[i]>=3n)all.add(String(2n-f[i]));if(i%3!==0&&m*m+9n-f[i]**2n>=3n)all.add(String(9n-f[i]**2n))}all.delete("0");const seen=new Set;let fq=0,mr=0;
 for(const [delta,type,arg]of record.axis_rejections){assert(!seen.has(delta)&&all.has(delta),"residual domain");seen.add(delta);const x=m*m+BigInt(delta),a=BigInt(arg);if(type==="factor"){assert(a>1n&&a<x&&x%a===0n,"proper divisor");fq++;continue}
 assert(type==="strong"&&x%2n===1n&&a>=2n&&a<x,"strong domain");let u=x-1n,s=0;while(u%2n===0n){s++;u/=2n}let y=pow(a,u,x);assert(y!==1n&&y!==x-1n,"strong initial");for(let j=1;j<s;j++){y=y*y%x;assert(y!==x-1n,"strong square")}mr++}
 assert(seen.size===all.size,"all competing axis indices");return {root_digits:String(m).length,prime_digits:String(p).length,root_bits:m.toString(2).length,prime_bits:p.toString(2).length,proper_divisors:fq,strong_composite_witnesses:mr,nonzero_axis_values:seen.size,original:"m²+11",eligible_prime_labels:record.witnesses,exit:0}
}
if(require.main===module){const fs=require("node:fs");for(const f of process.argv.slice(2))console.log(JSON.stringify(verifyActualPrime(JSON.parse(fs.readFileSync(f,"utf8")))))}
module.exports={verifyActualPrime};
