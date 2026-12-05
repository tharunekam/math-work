function primeFactors(n){let rest=n,fs=[];for(let t=2;t*t<=rest;t++){if(rest%t)continue;fs.push(t);while(!(rest%t))rest/=t}if(rest>1)fs.push(rest);return fs}
function primitive(g){const Q=2**g,M=Q-1,fs=primeFactors(M);for(let p=Q+1;p<2*Q;p+=2){function mul(x,y){let r=0;while(y){if(y&1)r^=x;y>>>=1;x*=2;if(x>=Q)x^=p}return r}function pow(k){let a=2,v=1;while(k){if(k&1)v=mul(v,a);a=mul(a,a);k>>>=1}return v}if(g===1)return 3;if(pow(M)===1&&fs.every(t=>pow(M/t)!==1))return p}throw Error('primitive')}
function verifySpectrum(g,h,j,batchedRaw) {
const Q=2**g,n=g*h,q=2**n,N=q-1,mod=primitive(n);let log=new Int32Array(q),exp=new Uint32Array(N*2),z=1;log.fill(-1);
for(let i=0;i<N;i++){if(log[z]>=0)throw Error('not primitive');log[z]=i;exp[i]=exp[i+N]=z;z*=2;if(z>=q)z^=mod}
const mul=(a,b)=>a&&b?exp[log[a]+log[b]]:0,inv=a=>{if(!a)throw Error('zero');return exp[N-log[a]]},sq=a=>mul(a,a),sigma=a=>a?exp[log[a]*2**(g*j)%N]:0;
const basis=Array.from({length:g},(_,i)=>exp[N/(Q-1)*i%N]),kk=[0];for(let b of basis){let l=kk.length;for(let k=0;k<l;k++)kk.push(kk[k]^b)}
const sub=new Set(kk),AS=new Int32Array(q),trail=x=>{let t=0;for(let i=0;i<g;i++){t^=x;x=sq(x)}if(t>1)throw Error('ground trace');return t};AS.fill(-1);for(let x=0;x<q;x++)AS[sq(x)^x]=x;const eta=kk.find(x=>trail(x)===1),Cs=kk.filter(x=>trail(x)===1);let counts=new Map(),original=new Map(),outer=0;
function tag(p,C){return p+C*q}
for(let p of kk)if(p)for(let C of Cs)counts.set(tag(p,C),trail(inv(mul(p,C)))?0:2)
for(let r=1;r<q;r++){if(sub.has(r))continue;let nr=r,den=1,u=r;for(let i=1;i<h;i++){u=sigma(u);if(i%2)den=mul(den,u);else nr=mul(nr,u)}
let R=mul(nr,inv(den)),r1=sigma(r),r2=sigma(r1),R1=sigma(R),A=sq(r)^R,B=r^R;if(!A||!B||R===1||mul(R,R1)!==sq(r))throw Error('ratio');
let bA=mul(B,inv(A)),scale=mul(mul(A,R^1),inv(sq(B))),K=mul(mul(mul(r^1,r1^1),mul(R^1,R1^1)),inv(sq(r))),kRatio=mul(K,inv(sigma(K)));
for(let C of Cs){let v=AS[mul(scale,C)];if(v<0)continue;for(let vv of [v,v^1]){let W=mul(bA,vv),W1=sigma(W),W2=sigma(W1),Z=mul(r^1,W)^1,Z2=mul(r2^1,W2)^1;if(!W||!Z||mul(mul(kRatio,sq(W1)),Z2)!==mul(mul(W,W2),Z))continue;
let p2=mul(mul(K,W1),inv(mul(mul(W,Z),sigma(Z))));if(!sub.has(p2)||!p2)throw Error('p');let p=p2;for(let i=1;i<g;i++)p=sq(p);let k=tag(p,C);counts.set(k,counts.get(k)+1);outer++}}}
if(batchedRaw){const H=new Uint32Array(q);for(let x=1;x<q;x++)H[x]=exp[(N-log[x]*(1+2**(g*j))%N)%N];for(let b=0;b<q;b++){let bb=sq(b),c=mul(eta,bb);for(let a=0;a<q;a++){let ac=sq(a)^c,n=ac^mul(a,b),t=H[n^b^1],w=t^H[n],B=mul(bb,w);if(!B||!sub.has(B))continue;let A=mul(ac,w)^t;if(!sub.has(A))continue;let u=mul(A,inv(B)),C=sq(u)^u^eta,k=tag(B,C);original.set(k,(original.get(k)||0)+1)}}for(let [k,v] of counts)if((original.get(k)||0)!==2*v)throw Error('raw fibre mismatch')}
let histogram={};for(let v of counts.values()){histogram[v]=(histogram[v]||0)+2}
return {g,relative_degree:h,shift:j,field_polynomial:mod,non_ground_targets:Q*(Q-1),outer_inputs:2*outer,full_enumerated:batchedRaw?q*q:0,histogram}}
const cases=[[1,3,1,true],[1,5,1,true],[1,5,2,true],[2,3,1,true],[2,5,1,true],[2,5,2,true],[3,3,1,true],[3,5,1,false],[3,5,2,false],[4,3,1,false],[4,5,1,false],[4,5,2,false]];
console.log(JSON.stringify(cases.map(a=>verifySpectrum(...a)),null,2));
