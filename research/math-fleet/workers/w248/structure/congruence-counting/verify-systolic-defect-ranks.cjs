'use strict';
const {mul,power,c2,c3}=require('./verify-extremal-first-spheres.cjs');
const eq=(a,b)=>a.join(',')===b.join(',');
const ident=[1n,0n,0n,1n], neg=a=>a.map(x=>-x), inv=a=>[a[3],-a[1],-a[2],a[0]];
const canon=a=>a.find(x=>x!==0n)<0n?neg(a):a, key=a=>canon(a).join(',');
const tr=a=>a[0]+a[3],must=(h,s)=>{if(!h)throw Error(s);};
const Q=10n**15n,ceil=(a,b)=>(a+b-1n)/b;
function constants(){
 const l=[],u=[];
 for(let k=1n;k<=5n;k++){
  let lo=Q,hi=8n*Q;
  while(hi-lo>1n){const m=(hi+lo)/2n;if(m*m-k*m*Q<=Q*Q)lo=m;else hi=m;}
  l[Number(k)]=lo;u[Number(k)]=hi;
 }
 const al=1348092734578734n,au=al+1n;
 must(al**4n<l[3]*Q**3n&&au**4n>u[3]*Q**3n,'alpha');
 for(const k of [1,2,4]){
  const d=21n*(BigInt(k)+1n)-1n;
  must(u[k]**21n*Q**(d-21n)<al**d,'exceptional digit');
 }
 must(u[5]*Q**2n<l[4]*al*Q,'ratio decreases');
 // q=sqrt(83)/lambda^2, compare q^42 alpha^4<1.
 must(83n**21n*au**4n*Q**80n<l[3]**84n,'matching cost');
 const xl=l[3]-ceil(u[3]**2n*Q,Q**2n+l[3]**2n);
 const xu=u[3]-l[3]**2n*Q/(Q**2n+u[3]**2n);
 const rl=xl*Q**3n/au**3n,ru=ceil(xu*Q**3n,al**3n);
 // 1.925 < -22 log(r)/log(alpha) < 1.926.
 must(ru**22000n*au**1925n<Q**23925n,'lower eleven-gap defect');
 must(rl**22000n*al**1926n>Q**23926n,'upper eleven-gap defect');
 must(101n*Q**4n<l[3]**4n,'strict one-percent separation');
 return {al,au,rl,ru};
}
function checkParity(){
 const gens=[[0,1,1,0],[1,1,0,1]];
 const vec=[[1,0],[0,1],[1,1]];
 let count=0,odd=0;
 for(let s=0;s<16;s++){
  const [a,b,c,d]=[3,2,1,0].map(i=>(s>>i)&1);if(((a*d-b*c)&1)!==1)continue;
  count++;const perm=vec.map(([x,y])=>vec.findIndex(([v,w])=>v===((a*x+b*y)&1)&&w===((c*x+d*y)&1)));
  const parity=((perm[0]>perm[1])+(perm[0]>perm[2])+(perm[1]>perm[2]))%2;
  if(parity){odd++;must((a+d)%2===0,'odd trace');}
  if(gens.some(g=>g.join()=== [a,b,c,d].join()))must(parity===1,'marked parity');
 }
 must(count===6&&odd===3,'parity census');
 return {groupElements:count,odd};
}
function testGapTraces(){
 const vals=Array.from({length:16},(_,i)=>mul(c2,power(c3,32+2*i)));
 const seen=new Set();
 function walk(left,start,w){
  if(!left){const n=tr(w).toString();must(!seen.has(n),'coincident modulus');seen.add(n);return;}
  for(let i=start;i<=vals.length-left;i++)walk(left-1,i+1,mul(w,vals[i]));
 }
 walk(11,0,ident);must(seen.size===4368,'subset census');return seen.size;
}
function explicitPairs(au){
 const gaps=Array.from({length:11},(_,i)=>2+2*i);
 const n=tr(gaps.reduce((w,g)=>mul(w,mul(c2,power(c3,g))),ident));
 const L=33+4*gaps.reduce((a,b)=>a+b,0);
 must((n*n-2n)*Q**BigInt(L-1)>n*au**BigInt(L-1),'true shortest relation');
 const S=[0n,-1n,1n,0n],T=[1n,1n,0n,1n],Ti=inv(T);
 const ends=new Map(),pairs=new Set(),signed=new Set();
 const residue=w=>w.map(a=>(a%n+n)%n).join(',');
 for(const gs of [gaps,[...gaps].reverse()])for(const e of [-1,1]){
  const digits=gs.flatMap(g=>[2,...Array(g).fill(3)]),word=[];
  let sign=e;
  for(const k of [...digits,...digits]){
   const mark=sign===1?T:Ti;for(let i=0;i<k;i++)word.push(mark);
   word.push(S);sign=-sign;
  }
  must(word.length===2*L,'mark cost');
  let p=word.slice(0,L).reduce(mul,ident),q=word.slice(L).reduce(mul,ident);
  for(let i=0;i<L;i++){
   const x=key(p),v=inv(q),y=key(v);
   must(!ends.has(x)&&x!==y,'distinct half endpoint');ends.set(x,y);
   must(residue(p)===residue(v)||residue(p)===residue(neg(v)),'principal pair');
   const v0=residue(p)===residue(v)?v:neg(v);
   pairs.add([x,y].sort().join('|'));
   for(const pos of [true,false])signed.add([pos?p:neg(p),pos?v0:neg(v0)].map(u=>u.join(',')).sort().join('|'));
   p=mul(mul(inv(word[i]),p),word[i+L]);
   q=mul(mul(inv(word[i+L]),q),word[i]);
  }
 }
 for(const [x,y] of ends)must(ends.get(y)===x,'opposite half is an involution');
 must(ends.size===4*L&&pairs.size===2*L&&signed.size===4*L,'first rank loss');
 return {modulus:String(n),firstRadius:L,projectiveEndpoints:ends.size,disjointSignedPairs:signed.size};
}
function main(){
 const {au,rl,ru}=constants();return {ratioTimes1e15:[String(rl),String(ru)],parity:checkParity(),separatedTraces:testGapTraces(),elevenGapFirstRank:explicitPairs(au)};
}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={main};
