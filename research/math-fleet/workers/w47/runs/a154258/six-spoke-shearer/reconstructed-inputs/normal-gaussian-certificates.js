"use strict";
function primeSmall(n){if(!Number.isSafeInteger(n)||n<2)return false;for(let p=2;p*p<=n;p+=(p===2?1:2))if(n%p===0)return false;return true;}
function gcdInt(a,b){while(b){const t=a%b;a=b;b=t;}return a;}
function normalPlan(N,d){
 for(let s=d+1;s<25000;s+=d){if(!primeSmall(s))continue;const t=Number(N%BigInt(s));if(!t)continue;
  let root=2,powers,logs;for(;root<s;root++){powers=[];logs=new Int32Array(s).fill(-1);let v=1;
   while(logs[v]===-1){logs[v]=powers.length;powers.push(v);v=v*root%s;}if(powers.length===s-1)break;}
  const shift=logs[t]%d;if(gcdInt(shift,d)!==1)continue;
  return {s,root,shift,powers,logs,d};
 }throw Error("no cyclic conductor");
}
function ring(N,plan,direct=false){
 const {d,s,shift,powers,logs}=plan,at=Array.from({length:s},(_,i)=>i?logs[i]%d:-1);
 const width=Math.ceil((2*N.toString(2).length+Math.ceil(Math.log2(s))+1)/4),red=x=>{x%=N;return x<0n?x+N:x;};
 const zero=Array(d).fill(0n),one=Array(d).fill(N-1n),eta=zero.slice();eta[0]=1n;
 const sigma=a=>Array.from({length:d},(_,i)=>a[(i-shift+d)%d]);
 function pack(a){const h=a.map(x=>x.toString(16).padStart(width,"0")),v=Array(s);
  for(let i=1;i<s;i++)v[s-1-i]=h[at[i]];v[s-1]="0".repeat(width);return BigInt("0x"+v.join(""));}
 function mul(a,b){let read;
  if(direct){read=e=>{let x=0n;for(let i=1;i<s;i++){const j=(e-i+s)%s;if(j)x+=a[at[i]]*b[at[j]];}return x%N;};}
  else {const x=pack(a),hex=(x*(b===a?x:pack(b))).toString(16);
   const part=e=>{const end=hex.length-e*width;if(end<=0)return 0n;return BigInt("0x"+hex.slice(Math.max(0,end-width),end));};
   read=e=>(part(e)+part(e+s))%N;}
  const c0=read(0);return Array.from({length:d},(_,i)=>red(read(powers[i])-c0));
 }
 function pow(a,e){if(!e)return one;const max=8,t=[a],aa=mul(a,a);for(let j=1;j<max;j++)t.push(mul(t[j-1],aa));
  const bits=e.toString(2);let z=one;for(let i=0;i<bits.length;){if(bits[i]==="0"){z=mul(z,z);i++;continue;}let hi=Math.min(bits.length,i+4);while(bits[hi-1]==="0")hi--;const w=parseInt(bits.slice(i,hi),2);for(let k=i;k<hi;k++)z=mul(z,z);z=mul(z,t[(w-1)/2]);i=hi;}return z;}
 function geometric(a,q){let z=one,g=zero;for(const bit of q.toString(2)){const t=mul(z,g);g=g.map((v,i)=>(v+t[i])%N);z=mul(z,z);
  if(bit==="1"){g=g.map((v,i)=>(v+z[i])%N);z=mul(z,a);}}return {sum:g,power:z};}
 return {zero,one,eta,mul,pow,sigma,red,geometric};
}
function generateNormal(N,d,primes){
 if(new Set(primes).size!==primes.length||primes.some(q=>!primeSmall(q)||N%BigInt(q)===0n))throw Error("auxiliary primes");
 const plan=normalPlan(N,d),A=ring(N,plan),M=primes.reduce((p,q)=>p*BigInt(q),1n),quot=N/M,r=N%M,digits=[];let carry=1n;
 for(let i=0;i<d;i++){digits.push([carry,carry*r/M]);carry=carry*r%M;}if(carry!==1n)throw Error("incompatible degree");
 const pending=new Set(primes),elements=[];
 for(let seed=1;seed<=20&&pending.size;seed++){const a=A.eta.map(v=>A.red(v-BigInt(seed))),g=A.pow(a,quot);
  let z=A.one;for(const [v,k] of digits){z=A.sigma(z);z=A.mul(z,A.mul(A.pow(g,v),A.pow(a,k)));}
  for(const q of pending){const beta=A.pow(z,M/BigInt(q)),test=A.geometric(beta,BigInt(q));if(test.sum.some(v=>v!==0n))continue;
   elements.push({q,seed,element:beta.map(String)});pending.delete(q);}
 }
 if(pending.size)throw Error("no primitive witness for "+[...pending]);elements.sort((a,b)=>a.q-b.q);
 const joint=elements.reduce((v,e)=>A.mul(v,e.element.map(BigInt)),A.one);
 if(String(A.sigma(joint))!==String(A.pow(joint,N%M)))throw Error("joint Frobenius compatibility");
 const exponents=[];let v=1n;for(let i=0;i<d;i++){exponents.push(String(v));v=v*r%M;}
 return {degree:d,conductor:plan.s,primitive_root:plan.root,sigma_shift:plan.shift,modulus:String(M),auxiliary_primes:primes.slice().sort((a,b)=>a-b),
 elements,joint_root:joint.map(String),exponents};
}
function auditNormal(N,cert){
 const d=cert.degree,plan=normalPlan(N,d),A=ring(N,plan,true);
 if(plan.s!==cert.conductor||plan.root!==cert.primitive_root||plan.shift!==cert.sigma_shift||gcdInt(plan.shift,d)!==1)throw Error("conductor");
 const seen=new Set(),eq=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);let joint=A.one,M=1n;
 for(const row of cert.elements){const q=row.q;if(!primeSmall(q)||N%BigInt(q)===0n||seen.has(q))throw Error("invalid marker");seen.add(q);
  const z=row.element.map(BigInt);if(z.length!==d||z.some(x=>x<0n||x>=N))throw Error("coefficient range");
  const t=A.geometric(z,BigInt(q));if(!eq(t.sum,A.zero)||!eq(t.power,A.one))throw Error("order witness");
  joint=A.mul(joint,z);M*=BigInt(q);}
 if(!eq([...seen].sort((a,b)=>a-b),cert.auxiliary_primes)||String(M)!==cert.modulus||!eq(joint,cert.joint_root.map(BigInt))||!eq(A.sigma(joint),A.pow(joint,N%M)))throw Error("joint witness");
 let v=1n;for(let i=0;i<d;i++){if(String(v)!==cert.exponents[i])throw Error("residue orbit");v=v*N%M;}if(v!==1n)throw Error("orbit length");
 return {degree:d,conductor:plan.s,markers:seen.size,modulus:String(M),direct_geometric_checks:seen.size,verified_scalar_orbit:true};
}
module.exports={normalPlan,ring,generateNormal,auditNormal};
