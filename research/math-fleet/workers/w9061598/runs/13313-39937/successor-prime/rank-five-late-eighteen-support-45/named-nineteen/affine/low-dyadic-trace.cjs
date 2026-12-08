"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
function classifyLowDyadic(d,parameters){
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),J=26626n,F=1238926361552897n,E=J*C,least=72057594038050819n;
 const primes=[];for(let x=2;x<=5000;x++)if(primes.every(p=>p*p>x||x%p))primes.push(x);
 let N=1n;for(const [b,k] of parameters)N*=BigInt(b)**(1n<<BigInt(k+1))-1n;
 for(const p of primes){const q=BigInt(p);while(N%q===0n)N/=q;}
 const mod=x=>{x%=N;return x<0n?x+N:x;},gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a;},inv=y=>{let a=N,b=mod(y),u=0n,v=1n;while(b){const t=a/b;[a,b]=[b,a-t*b];[u,v]=[v,u-t*v];}return a===1n?mod(u):null;};
 let common=N;const D=BigInt(d),steps=[];for(let seed=2;seed<=32;seed++){const u=BigInt(seed),den=inv(u*u-D);if(den===null)continue;const t=mod(2n*(u*u+D)*den);let x=2n,y=t,a=0n,b=1n;for(const c of E.toString(2)){const z=mod(x*y-t),aa=mod(a*a),h=mod(t*aa+2n*a*b),v=mod(b*b-aa);if(c==="1"){x=z;y=mod(y*y-2n);a=mod(t*h+v);b=-h;}else{y=z;x=mod(x*x-2n);a=h;b=v;}}const direct=mod(t*a+2n*b);if(direct!==x)throw Error('quadratic trace mismatch');common=gcd(common,x-2n);steps.push({seed,trace:String(t),scalar:String(x),direct:String(direct),gcd:String(common)});if(common<least)break;}
 if(common>=least)throw Error("large unremoved joint divisor "+String(common));return {d,parameters,bits:N.toString(2).length,exponentBits:E.toString(2).length,gcd:String(common),steps};
}
if(require.main===module){const z=JSON.parse(fs.readFileSync(path.join(__dirname,process.argv[2])));assert.deepEqual(classifyLowDyadic(z.d,z.parameters),z);console.log("Verified",z.d,z.gcd);}
module.exports={classifyLowDyadic};
