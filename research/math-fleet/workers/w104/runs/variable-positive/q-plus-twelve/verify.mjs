// Run with Node.js: node verify.mjs finite.json
import { readFileSync } from 'node:fs';
function gcd(a,b){while(b){[a,b]=[b,a%b];}return a;}
function bitLength(a){return a.toString(2).length;}
function modPoly(a,b){while(a && bitLength(a)>=bitLength(b)) a^=b<<BigInt(bitLength(a)-bitLength(b));return a;}
function gcdPoly(a,b){while(b){[a,b]=[b,modPoly(a,b)];}return a;}
function squared(a,mod){let s=0n;for(let j=0n;(1n<<j)<=a;j++)if(a&(1n<<j))s|=1n<<(2n*j);return modPoly(s,mod);}
function field(n,p){if(bitLength(BigInt(p))!==n+1)throw Error("field modulus degree");
 let u=2n;for(let i=1;i<=n;i++){u=squared(u,BigInt(p));if(i<=n/2&&gcdPoly(u^2n,BigInt(p))!==1n)throw Error("reducible field");}if(u!==2n)throw Error("Frobenius failure");
 const q=2**n;
 function mul(a,b){let s=0;for(let i=0;i<n;i++){if(b&(1<<i))s^=a;a<<=1;if(a&q)a^=p;}return s;}
 function pow(a,d){let v=1;for(const bit of d.toString(2)){v=mul(v,v);if(bit==="1")v=mul(v,a);}return v;}
 return {mul,pow};}
function verify(rows){
 if(rows.length!==21||rows.some((r,i)=>r.m!==i+1))throw Error("incomplete range");
 const results=[];
 for(const r of rows){
  const m=r.m,q=2**m,d=q+12;
  if(new Set(r.inputs.map(x=>JSON.stringify(x))).size!==r.inputs.length)throw Error("duplicate inputs");
  if(r.mode==="full-polynomial"){
   const {mul,pow}=field(2*m,r.modulus);
   const M=q*q-1, seq=new Uint32Array(M+1);let x=1,v=1,step=pow(2,d);
   const seen=new Uint8Array(M+1);
   for(let i=0;i<M;i++){if(seen[x])throw Error("primitive element repeated");seen[x]=1;seq[x]=v;x=mul(x,2);v=mul(v,step);}
   const c=new Uint32Array(M+1);let exact=0;for(let t=0;t<=M;t++)exact=Math.max(exact,++c[seq[t]^seq[t^1]]);
   if(exact!==r.exact||c[r.output]!==exact||r.inputs.length!==Math.min(6,exact)||r.inputs.some(t=>(seq[t]^seq[t^1])!==r.output))throw Error("exhaustive replay "+m);
  } else if(r.mode==="quadratic-tower"){
   const {mul,pow}=field(m,r.modulus);let z=r.eta,tr=0;
   for(let j=0;j<m;j++){tr^=z;z=mul(z,z);}if(tr!==1)throw Error("split tower");
   const prod=([a,b],[c,e])=>[mul(a,c)^mul(r.eta,mul(b,e)),mul(a,e)^mul(b,c)^mul(b,e)];
   const power=(x,n)=>{let v=[1,0];for(const bit of n.toString(2)){v=prod(v,v);if(bit==="1")v=prod(v,x);}return v;};
   if(r.inputs.length!==6)throw Error("wrong fibre size");for(let [a,b] of r.inputs){
    if(a<0||a>=q||b<0||b>=q)throw Error("coordinates");let v=power([a,b],d),w=power([a^1,b],d);
    if((v[0]^w[0])!==r.output[0]||(v[1]^w[1])!==r.output[1])throw Error("direct tower replay "+m);}
  } else throw Error("mode");
  results.push({m,exponent:d,gcd:gcd(d,q*q-1),...(r.exact?{exact:r.exact}:{lower_bound:6})});}
 return results;}
const summary=verify(JSON.parse(readFileSync(process.argv[2],"utf8")));
console.log(JSON.stringify(summary,null,2));
