function change(n,lm,pow,d,points,gens) {const q=1n<<BigInt(n),mask=q-1n;const dim=x=>x.toString(2).length-1;
for(let generator of gens) {let table=new Map(),p=1n;
function reduce(v,c){while(v){let row=table.get(dim(v));if(!row)break;v^=row[0];c^=row[1]}return [v,c]}
for(let i=0;i<n;i++){let [v,c]=reduce(p,1n<<BigInt(i));if(!v)break;table.set(dim(v),[v,c]);p=lm(p,generator)}
if(table.size!==n)continue;
let mod=reduce(p,q)[1];function proj(x){let [v,c]=reduce(x,0n);if(v)throw Error('basis projection');return c}
let vals=points.map(x=>pow(x,d)^pow(x^1n,d));if(new Set(vals).size!=1||new Set(points.map(String)).size!==points.length)throw Error('original six');
let y=vals[0],iv=(a,b)=>{let t=0n,u=1n,r=b,s=a;while(s){let k=r/s;[r,s]=[s,r-k*s];[t,u]=[u,t-k*u]}if(r!=1n)throw Error('inverse');return (t%b+b)%b};
let di=iv(d,mask);let inversePoints=points.map(x=>lm(pow(x,d),pow(y,mask-1n)));let invy=pow(pow(y,mask-1n),di);if(!inversePoints.every(x=>(pow(x,di)^pow(x^1n,di))===invy))throw Error('inverse normalization');
return {dimension:n,modulus_hex:'0x'+mod.toString(16),rows:[[d,points,y],[di,inversePoints,invy]].map(([e,zs,k])=>({exponent:String(e),output_hex:'0x'+proj(k).toString(16),inputs_hex:zs.map(z=>'0x'+proj(z).toString(16))}))}
}throw Error('full generator not found')}
function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}
function relativePeaks(g,h,j) {
const Q=2**g,n=g*h,q=2**n,N=q-1,mod=primitive(n);let log=new Int32Array(q),exp=new Uint32Array(N*2),z=1;log.fill(-1);
for(let i=0;i<N;i++){if(log[z]>=0)throw Error('not primitive');log[z]=i;exp[i]=exp[i+N]=z;z*=2;if(z>=q)z^=mod}
const mul=(a,b)=>a&&b?exp[log[a]+log[b]]:0,inv=a=>{if(!a)throw Error('zero');return exp[N-log[a]]},sq=a=>mul(a,a),sigma=a=>a?exp[log[a]*2**(g*j)%N]:0;
const basis=Array.from({length:g},(_,i)=>exp[N/(Q-1)*i%N]),kk=[0];for(let b of basis){let l=kk.length;for(let k=0;k<l;k++)kk.push(kk[k]^b)}
const sub=new Set(kk),AS=new Int32Array(q),trail=x=>{let t=0;for(let i=0;i<g;i++){t^=x;x=sq(x)}if(t>1)throw Error('ground trace');return t};AS.fill(-1);for(let x=0;x<q;x++)AS[sq(x)^x]=x;const eta=kk.find(x=>trail(x)===1),Cs=kk.filter(x=>trail(x)===1);let samples=new Map();let counts=new Map(),original=new Map(),outer=0;
function tag(p,C){return p+C*q}
for(let p of kk)if(p)for(let C of Cs)counts.set(tag(p,C),trail(inv(mul(p,C)))?0:2)
for(let r=1;r<q;r++){if(sub.has(r))continue;let nr=r,den=1,u=r;for(let i=1;i<h;i++){u=sigma(u);if(i%2)den=mul(den,u);else nr=mul(nr,u)}
let R=mul(nr,inv(den)),r1=sigma(r),r2=sigma(r1),R1=sigma(R),A=sq(r)^R,B=r^R;if(!A||!B||R===1||mul(R,R1)!==sq(r))throw Error('ratio');
let bA=mul(B,inv(A)),scale=mul(mul(A,R^1),inv(sq(B))),K=mul(mul(mul(r^1,r1^1),mul(R^1,R1^1)),inv(sq(r))),kRatio=mul(K,inv(sigma(K)));
for(let C of Cs){let v=AS[mul(scale,C)];if(v<0)continue;for(let vv of [v,v^1]){let W=mul(bA,vv),W1=sigma(W),W2=sigma(W1),Z=mul(r^1,W)^1,Z2=mul(r2^1,W2)^1;if(!W||!Z||mul(mul(kRatio,sq(W1)),Z2)!==mul(mul(W,W2),Z))continue;
let p2=mul(mul(K,W1),inv(mul(mul(W,Z),sigma(Z))));if(!sub.has(p2)||!p2)throw Error('p');let p=p2;for(let i=1;i<g;i++)p=sq(p);let k=tag(p,C);counts.set(k,counts.get(k)+1);if(!samples.has(k))samples.set(k,[]);samples.get(k).push([r,W]);outer++}}}
const peak=Math.max(...counts.values());const targets=[...counts.entries()].filter(([k,v])=>v===peak);let [key]=targets[0];let p=key%q,C=Math.floor(key/q),omega=AS[C^eta];if(omega<0||!sub.has(omega))throw Error('missing ground scalar');
const bd=BigInt(q),mask=bd-1n;function lm(x,y){let a=Number(x&mask),b=Number(x/ bd),c=Number(y&mask),d=Number(y/bd),ac=mul(a,c),be=mul(b,d);return BigInt(ac^mul(be,eta))+bd*BigInt(mul(a^b,c^d)^ac)}
function pw(x,e){let y=1n;while(e){if(e&1n)y=lm(y,x);x=lm(x,x);e>>=1n}return y}function sqrt(x){for(let i=1;i<2*n;i++)x=lm(x,x);return x}
const norm=bd*bd-1n,bbase=bd-1n-(1n<<BigInt(g*j)),d=bbase+(bd-1n)*(((bd+2n-bbase)*(bd/2n))%(bd+1n));const Y=BigInt(mul(p,omega))+bd*BigInt(p),y=sqrt(Y);let xs=[];
for(let [r,W] of samples.get(key)||[]){let T=mul(r,W),vi=inv(W^T);const x=sqrt(BigInt(mul(omega^T,vi))+bd*BigInt(vi));xs.push(x)}
for(let a of kk)for(let b of kk){let x=BigInt(a)+bd*BigInt(b);if((pw(x,d)^pw(x^1n,d))===y)xs.push(x)}
if(xs.length!==peak||new Set(xs).size!==peak||xs.some(x=>(pw(x,d)^pw(x^1n,d))!==y))throw Error('original peak');
let model=change(2*n,lm,pw,d,xs,Array.from({length:64},(_,i)=>bd^BigInt(i+2)));
return {g,h,j,field_polynomial:mod,eta,p,C,attaining_targets:2*targets.length,maximum_on_quadratic_subfield_outside_ground:peak,binary:{family:'inverse',g,h,j,expected_base:String(bbase),fibre_size:peak,...model}}}
console.log(JSON.stringify([[4,5,1],[4,5,2],[4,3,1]].map(t=>relativePeaks(...t)),null,2));
