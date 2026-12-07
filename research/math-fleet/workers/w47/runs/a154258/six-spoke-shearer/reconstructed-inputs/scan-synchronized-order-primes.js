"use strict";
function scanAuxiliaryInterval(n,lo,hi,degrees){
 if(lo<2||hi<lo||hi>2000000000||hi-lo>140000000)throw Error("unsupported prime interval");
 const wanted=new Set(degrees),out=Object.fromEntries(degrees.map(d=>[d,[]]));
 function gcd(a,b){while(b)[a,b]=[b,a%b];return a;}
 const lcm=degrees.reduce((a,b)=>a/gcd(a,b)*b,1);if(!Number.isSafeInteger(lcm))throw Error("order modulus too large");
 const ps=[];for(let i=2;i*i<=hi;i++)if(ps.every(q=>i%q!==0))ps.push(i);
 const div=[];for(let i=2,x=lcm;i<=x;i++){if(x%i)continue;div.push(i);while(x%i===0)x/=i;}
 function mul(a,b,p){if(p<94906266)return a*b%p;const l=b%32768,k=(b-l)/32768;return (((a*k)%p)*32768+a*l)%p;}
 function pow(a,k,p){let x=1;while(k){if(k%2)x=mul(x,a,p);k=Math.floor(k/2);if(k)a=mul(a,a,p);}return x;}
 let primes=lo<=2&&hi>=2?1:0,eligible=0;
 const first=Math.max(3,lo+(lo%2===0?1:0)),width=1<<20;
 for(let a=first;a<=hi;a+=2*width){const end=Math.min(hi,a+2*width-2),size=Math.floor((end-a)/2)+1,mark=new Uint8Array(size);
  for(const q of ps){if(q===2)continue;if(q*q>end)break;let p=Math.max(q*q,Math.ceil(a/q)*q);if(p%2===0)p+=q;for(let j=(p-a)/2;j<size;j+=q)mark[j]=1;}
  for(let j=0;j<size;j++)if(!mark[j]){const p=a+2*j;primes++;let h=gcd(p-1,lcm);if(!degrees.some(d=>h%d===0))continue;eligible++;
   const v=Number(n%BigInt(p));if(!v||pow(v,h,p)!==1)continue;
   for(const q of div)while(h%q===0&&pow(v,h/q,p)===1)h/=q;
   if(wanted.has(h))out[h].push(p);
  }
 }
 for(const [d,qs] of Object.entries(out))for(const q of qs){const m=BigInt(q),v=n%m;let a=1n,i=0;do{a=a*v%m;i++;}while(a!==1n&&i<=Number(d));if(i!==Number(d)||a!==1n)throw Error("exact multiplicative order");}
 return {lo,hi,degrees,prime_count:primes,eligible,orders:out};
}
const selectedDegrees=[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,20,21,22,24,25,26,27,28,30,32,33,34,35,36,39,40,42,44,45,48,49,50,51,52,54,55,56,60,63,70,72,80,84,90,105,112,120,126];
module.exports={selectedDegrees,scanAuxiliaryInterval};
if(require.main===module){const fs=require("node:fs"),path=require("node:path"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8")),n=BigInt(read("1119-partial-orders.json").cofactor);
 if(process.argv[2]==="--generate"){const [lo,hi]=process.argv.slice(3,5).map(Number);const result=scanAuxiliaryInterval(n,lo,hi,selectedDegrees);fs.writeFileSync(process.argv[5],JSON.stringify(result)+"\n",{flag:"wx"});}
 else for(const f of process.argv.slice(2)){const z=read(f),r=scanAuxiliaryInterval(n,z.lo,z.hi,z.degrees);if(JSON.stringify(z)!==JSON.stringify(r))throw Error("interval mismatch");console.log(f,z.prime_count,z.eligible);}}
