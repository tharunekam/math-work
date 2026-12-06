'use strict';
// Exact dyadic-prefix verifier for the factorial-moment cardinality reduction.

function leading(nMax){const f=[1n];for(let i=1;i<=nMax+2;i++)f[i]=f[i-1]*BigInt(i);
let cases=[],eligible=0;const cache=new Map();
function upper(d,n,m){let key=d+'-'+n+'-'+m;if(cache.has(key))return cache.get(key);let tr=1n,s=1n,q=1n;
for(let j=1;j<=Math.min(n,4);j++){const b=BigInt(m*(d+n-j))*((1n<<BigInt(j))-1n)*(1n<<BigInt(n-j));tr*=((1n<<BigInt(n-j+1))-1n);s=s*b+tr;q*=b}if(n>4){s=s*BigInt(m-1)+tr;q*=BigInt(m-1)}cache.set(key,[s,q]);return [s,q]}
for(let s=3;s<=nMax;s+=2){if(s%3===1)continue;for(let t=3;t<=nMax;t+=2){if(s===t+2)continue;eligible++;let a=f[s],b=f[t+2]/2n,j0=b.toString(2).length-a.toString(2).length;
for(let j=j0-2;j<=j0+2;j++){let A=a<<BigInt(Math.max(0,j)),B=b<<BigInt(Math.max(0,-j)),delta=A>B?A-B:B-A;if(!delta)throw Error('dyadic equality');
for(let m=2;BigInt(m)*delta<(A>B?A:B);m*=2){let [su,sv]=upper(1,s,m),[tu,tv]=upper(3,t,m);let ll=BigInt(s*m),rr=BigInt((t+2)*m);
if((ll+1n)*tv*A<tu*ll*B&&(rr+1n)*sv*B<su*rr*A)cases.push([s,t,m,j])}
}}}return {eligible,cases}}
function fast(s,t,M,dif,cap,carry=null){const B=448,J=32,unit=1n<<BigInt(B),mask=unit-1n;const fact=[1n];for(let i=1;i<=Math.max(s,t)+2;i++)fact[i]=fact.at(-1)*BigInt(i);
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a}
let left=fact[s]<<BigInt(Math.max(0,dif)+1),right=fact[t+2]<<BigInt(Math.max(0,-dif));const gcd0=gcd(left,right);left/=gcd0;right/=gcd0;
function kit(d,n){const den=Array.from({length:J+1},(_,k)=>BigInt(Math.max(1,d+n-k))), coef=[1n];for(let k=1;k<=J;k++)coef[k]=coef[k-1]*BigInt(d+k-1)&mask;return {d,n,den,coef,err:BigInt(3*n*(J+1)+2)}}
const ks=kit(1,s),kt=kit(3,t);
function initial(){return {ls:[unit],es:[1n],total:unit,low:1n}}
function add(st,e,k){const shift=BigInt(e),max=Math.min(st.ls.length,J),ls=st.ls.slice(),es=st.es.slice();let total=st.total,low=st.low;
for(let j=max;j>=1;j--){let val=(st.ls[j-1]>>shift)/k.den[j];ls[j]=(st.ls[j]||0n)+val;total+=val;let v=(st.es[j-1]<<shift)&mask;es[j]=((st.es[j]||0n)+v)&mask;low=(low+v*k.coef[j])&mask}
return {ls,es,total,low}}
const sum=E=>E.reduce((s,i)=>s+i,0);
function exact(E,d){let v=[1n];for(let e of E){v.push(0n);for(let j=v.length-1;j>0;j--)v[j]+=v[j-1]<<BigInt(e)}let b=1n,z=1n;for(let j=1;j<v.length;j++){b*=BigInt(d+j-1);z+=v[j]*b}return z}
const v2=a=>(a&-a).toString(2).length-1;
function close(Y,d,E,n,j){let x=exact(E,d);E=E.slice();while(x<Y&&E.length<n){let h=v2(Y-x);if(h<=j)return null;E.push(h);j=h;x=exact(E,d)}return x===Y&&E.length===n?E:null}
function hi(st,k,j){let C=k.err;for(let i=0;i<st.ls.length;i++){let v=BigInt(Math.max(1,k.d+k.n-1-i));C+=(st.ls[i]+v-1n)/v}return st.total+k.err+((4n*C+((1n<<BigInt(j+2))-2n))/((1n<<BigInt(j+2))-1n))}
function ext(E,k){let st=initial();for(let e of E)st=add(st,e,k);return st}
const m=Math.log2(M);let work=carry?carry.pending.map(([S,T,j])=>[S,T,j,ext(S,ks),ext(T,kt)]):[[[m],[m],m,add(initial(),m,ks),add(initial(),m,kt)]];
let cnt=0,visited=carry?.visited||0,max=carry?.max||0,open=carry?.open||[],hits=carry?.hits||[],fallback=carry?.fallback||0;
while(work.length&&cnt<cap){let [S,T,j,A,F]=work.pop();cnt++;visited++;max=Math.max(max,j);
if(S.length===s||T.length===t){if(S.length===s){let Y=exact(S,1),Z=close(Y,3,T,t,j);if(Z&&sum(S)-sum(Z)===dif)hits.push([S,Z])}else{let Y=exact(T,3),Z=close(Y,1,S,s,j);if(Z&&sum(Z)-sum(T)===dif)hits.push([Z,T])}continue}
if(left*hi(A,ks,j)<right*F.total||right*hi(F,kt,j)<left*A.total)continue;
if(j>B-30){fallback++;let r=s-S.length,q=t-T.length,a=fact[r]*exact(S,1+r),b=fact[q+2]*exact(T,3+q);let a1=facTerm(r-1,S,r),b1=facTerm(q+1,T,q+2),k=dif+sum(T)-sum(S)+1,as=BigInt(Math.max(k,0)),bs=BigInt(Math.max(-k,0)),width=(1n<<BigInt(j+2))-1n;
if(((a*width+4n*a1)<<as)<(b<<bs)*width||((b*width+4n*b1)<<bs)<(a<<as)*width)continue}
let delta=(A.low-F.low)&mask;if(!delta){delta=exact(S,1)-exact(T,3);if(!delta){open.push([S,T]);continue}if(delta<0n)delta=-delta}
let e=v2(delta);if(e<=j)continue;
work.push([[...S,e],T,e,add(A,e,ks),F],[S,[...T,e],e,A,add(F,e,kt)]);
for(let k=j+1;k<e;k++)work.push([[...S,k],[...T,k],k,add(A,k,ks),add(F,k,kt)])
}
function facTerm(i,E,d){return fact[i]*exact(E,d)}
return {visited,max,open,hits,fallback,pending:work.map(([S,T,j])=>[S,T,j])}}

module.exports = {leading, fast};

if (require.main === module) {
  const fs=require('node:fs');
  const assert=require('node:assert/strict');
  const maximum=Number(process.argv[2]||301);
  if(!Number.isSafeInteger(maximum)||maximum<3||maximum>1001)throw Error('Maximum must be an integer from 3 to 1001.');
  const {eligible,cases}=leading(maximum);
  const receiptPath=__dirname+'/fixed-cardinality-'+maximum+'.json';
  const writeReceipt=process.argv.includes('--write');
  const rows=cases.map(([s,t,M,j])=>{
    let state=null;
    do { state=fast(s,t,M,j,10000,state); } while(state.pending.length);
    if(state.open.length||state.hits.length)throw Error(JSON.stringify({s,t,M,j,open:state.open,hits:state.hits}));
    return [s,t,M,j,state.visited,state.max,state.fallback,state.open.length,state.hits.length];
  });
  const result={maximum_cardinality:maximum,eligible_cardinality_pairs:eligible,surviving_cardinality_pairs:new Set(cases.map(r=>r.slice(0,2).join(','))).size,nodes:rows.reduce((s,r)=>s+r[4],0),maximum_exponent_visited:Math.max(...rows.map(r=>r[5])),rows};
  if(writeReceipt)fs.writeFileSync(receiptPath,JSON.stringify(result)+'\n');
  else assert.deepEqual(result,JSON.parse(fs.readFileSync(receiptPath,'utf8')));
  console.log('Verified',rows.length,'cases and',result.nodes,'prefixes.');
}
