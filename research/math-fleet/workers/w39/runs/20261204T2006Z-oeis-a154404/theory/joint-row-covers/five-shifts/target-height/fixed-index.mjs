// node fixed-index.mjs generic-lift-certificate.json [surviving-t.json]
// Input certificate SHA 547e5d36a8a418f02be53b8f493fd8f07619c25c.
// The optional last file contains every surviving t in increasing order.
// Counts units modulo all prime factors, including unknown factors of composites.
// For p<=2T strip its power from both Catalan recurrence factors and keep the
// p-adic unit and valuation. For a cofactor m with every prime >2T, (t+1)! is a
// unit modulo m for t<=T. Multiply C_t-z by this denominator and test gcds of
// products over blocks of 96. A product coprime to m proves that every factor
// in the block is coprime to m. A positive gcd triggers individual checks.
import {readFileSync,writeFileSync} from "node:fs";
function baseCRT(res,parity){function norm(x,m){return(x%m+m)%m;}let M=2n,R=BigInt(parity);for(const[ss,rr]of res){const m=BigInt(ss),r=BigInt(rr);let a=M,b=m,u=1n,v=0n;while(b){const h=a/b;[a,b]=[b,a%b];[u,v]=[v,u-h*v];}if(a!==1n)throw Error("incompatible moduli");R+=M*norm((r-R)*u,m);M*=m;}return [M,R];}
function fastFibMod(n,m){let a=0n,b=1n;for(const bit of n.toString(2)){const h=a*((b<<1n)-a)%m,i=(a*a+b*b)%m;if(bit==='0'){a=h<0n?h+m:h;b=i;}else{a=i;b=(h+i)%m;if(b<0n)b+=m;}}return[a,b];}
function targetSieve(cert,s,T){
 const rules=cert.base.residues.concat(cert.groups.flatMap(group=>group.moduli.map(z=>[z.modulus,z.residue])));
 function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a;}
 const mark=new Uint8Array(2*T+1),primes=[];
 for(let p=2;p<=2*T;p++)if(!mark[p]){primes.push(p);for(let j=p*p;j<=2*T;j+=p)mark[j]=1;}
 const out=new Uint8Array(T+1);out[0]=1;
 for(let t=1;t<=T;t++)if((cert.base.parity+Number(s%3!==0)+Number(((t+1)&t)===0))%2===0)out[t]=1;
 const eligible=out.reduce((n,b)=>n+!b,0),small=[],rough=[];
 for(const [ms,rs]of rules){let m=BigInt(ms),r=BigInt(rs);
  for(const pn of primes){const p=BigInt(pn);if(m%p)continue;small.push([pn,Number((r-fastFibMod(s,p)[0]+p)%p)]);while(m%p===0n)m/=p;if(m===1n)break;}
  if(m>1n)rough.push([m,(r-fastFibMod(s,m)[0]+m)%m]);}
 for(const [p,z]of small){
  const inv=new Uint32Array(p);inv[1]=1;
  for(let n=2;n<p;n++)inv[n]=p-Math.floor(p/n)*inv[p%n]%p;
  let unit=1,v=0;
  for(let t=0;t<T;t++){let a=4*t+2,b=t+2;
   while(a%p===0){a/=p;v++;}while(b%p===0){b/=p;v--;}
   unit=unit*(a%p)%p*inv[b%p]%p;
   if((v?0:unit)===z)out[t+1]=1;
  }
 }
 const afterSmall=out.reduce((n,b)=>n+!b,0);
 const beforeRough=Array.from(out.keys()).filter(i=>!out[i]);
 for(const [m,z]of rough){
  let n=1n,denz=z,product=1n,batch=[];
  function flush(){if(gcd(product,m)>1n)for(const [t,x]of batch)if(gcd(x,m)>1n)out[t]=1;product=1n;batch=[];}
  for(let t=0;t<T;t++){n=n*BigInt(4*t+2)%m;denz=denz*BigInt(t+2)%m;
   if(out[t+1])continue;const x=n>=denz?n-denz:n-denz+m;product=product*x%m;batch.push([t+1,x]);
   if(batch.length===96)flush();
  }
  flush();
 }
 return {s,T,eligible,smallPrimes:small.length,roughCofactors:rough.length,afterSmall,newlyRemovedByRough:beforeRough.filter(i=>out[i]),survivors:Array.from(out.keys()).filter(i=>!out[i])};
}
function sha1ascii(s) {
 const L=s.length;let a=new Uint8Array(Math.ceil((L+9)/64)*64);for(let i=0;i<L;i++)a[i]=s.charCodeAt(i);a[L]=128;
 const v=new DataView(a.buffer);v.setUint32(a.length-4,L*8);
 let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];
 const rot=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let i=0;i<a.length;i+=64){
  let w=new Int32Array(80);for(let j=0;j<16;j++)w[j]=v.getUint32(i+4*j);for(let j=16;j<80;j++)w[j]=rot(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);
  let [A,B,C,D,E]=h;
  for(let j=0;j<80;j++){let f=j<20?(B&C)|(~B&D):j<40?B^C^D:j<60?(B&C)|(B&D)|(C&D):B^C^D;let k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;
   let T=(rot(A,5)+f+E+k+w[j])|0;E=D;D=C;C=rot(B,30);B=A;A=T;
  } h=h.map((v,j)=>(v+[A,B,C,D,E][j])|0);
 } return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
const cert=JSON.parse(readFileSync(process.argv[2],"utf8")),s=1986;
const rules=cert.base.residues.concat(cert.groups.flatMap(g=>g.moduli.map(z=>[z.modulus,z.residue])));
const [M,R]=baseCRT(rules,cert.base.parity),f=fastFibMod(s,M)[0];
// F_1986 < 2^1986 < M, so this modular value is its integer value.
if (!(M > (1n<<BigInt(s)))) throw Error("Actual Fibonacci value not justified");
let cat=1n,t=0n;
while (cat+f+3n<=R) {cat=cat*(4n*t+2n)/(t+2n);t++;}
const T=Number(t-1n);
function gcd(a,b){if(a<0n)a=-a;while(b)[a,b]=[b,a%b];return a;}
let zeroGcd=1n;
for(const [ms,rs]of rules){const m=BigInt(ms);zeroGcd*=gcd(BigInt(rs)-fastFibMod(s,m)[0],m);}
let fact=1n;for(let i=2n;i<=200000n;i++)fact=fact*i%zeroGcd;
const {survivors,...counts}=targetSieve(cert,s,T);
const output={...counts,crtModulusDigits:String(M).length,leastTargetDigits:String(R).length,
 oddPartGcdForZeroShift:String(zeroGcd),gcdWith200000Factorial:String(gcd(fact,zeroGcd)),
 survivingRows:survivors.length,survivorListSha1:sha1ascii(JSON.stringify(survivors)),
 firstTen:survivors.slice(0,10),lastTen:survivors.slice(-10)};
if(process.argv[3])writeFileSync(process.argv[3],JSON.stringify(survivors)+"\n");
process.stdout.write(JSON.stringify(output,null,2)+"\n");
