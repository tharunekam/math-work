'use strict';
const {principalAndCuspCensus,shortPowerLift,smallK,checkWord}=require('./verify-principal-and-cusp-through-50.cjs');
function cyclicDistances(n,L){
 const K=Math.ceil(L/2);let a=0,F=1;for(let i=0;i<K+4;i++)[a,F]=[F,a+F];const expected=2*a-6;
 const head=new Int32Array(n*n),next=new Int32Array(expected+1),top=new Int32Array(expected+1),bot=new Float64Array(expected+1),depth=new Uint8Array(expected+1);
 const mod=x=>(x%n+n)%n,lowerBase=1000000;let count=0;
 function add(A,r){
  if(r>K)return;let [a,b,c,d]=A;let idx=++count;const c0=mod(c),d0=mod(d),key=c0*n+d0,opp=mod(-c)*n+mod(-d),neg=opp<key,sign=neg?-1:1;
  if(c<0||!c&&d<0){c=-c;d=-d;}if(Math.abs(c)>=lowerBase/2||Math.abs(d)>=lowerBase/2)throw Error('row precision');
  bot[idx]=c*lowerBase+d+lowerBase/2;top[idx]=mod(sign*a)*n+mod(sign*b);depth[idx]=r;
  const k=neg?opp:key;next[idx]=head[k];head[k]=idx;
 }
 const rot=([a,b,c,d])=>[b,-a,d,-c],tran=([a,b,c,d],s)=>[a,b+s*a,c,d+s*c];
 function visit(g,r,s){
  if(r>=K)return;
  const x=tran(g,s),y=rot(x);add(x,r+1);add(y,r+2);visit(x,r+1,s);
  if(r+2>K)return;
  const z=tran(y,s),w=rot(z);add(w,r+2);add(z,r+3);visit(w,r+2,-s);
 }
 add([1,0,0,1],0);add([0,-1,1,0],1);for(const s of [-1,1])visit([1,0,0,1],0,s);
 if(count!==expected)throw Error('hex-tree count '+count+' vs '+expected);
 const mixed=new Uint8Array(Math.floor(n/2)+1);mixed.fill(255);let pairTests=0;
 for(const h of head)for(let i=h;i;i=next[i])for(let j=next[i];j;j=next[j]){
  const cost=depth[i]+depth[j];if(cost>L||bot[i]===bot[j])continue;pairTests++;
  const a=Math.floor(top[i]/n),b=top[i]%n,c=Math.floor(top[j]/n),d=top[j]%n;
  const e=mod(b*c-a*d),k=Math.min(e,n-e);if(cost<mixed[k])mixed[k]=cost;
 }
 return {n,L,ballRadius:K,halfwords:count,pairTests,mixed:Array.from(mixed)};
}
function verify(){
 const census=principalAndCuspCensus(46,1341,46),direct=[],volume=[],difficult=new Map(),detailed=[];
 for(const [n,arr] of census.powers){
  const R=new Set(arr.map(x=>x[0]));
  for(let k=25;200*k<=93*n;k++){
   if(![-1,0,1].some(e=>{const y=(2*k+e)%n;return R.has(Math.min(y,n-y));}))continue;
   const test=smallK(n,k);if(test.diameterTooLarge){volume.push([n,k,test.upper,test.group]);continue;}
   const w=shortPowerLift(n,k,k);
   if(w){checkWord(n,k,w);direct.push([n,k,w.length]);continue;}
   const row=difficult.get(n)||[];row.push(k);difficult.set(n,row);
  }
 }
 for(const [n,ks]of difficult){
  const L=Math.max(...ks)+2,dist=cyclicDistances(n,L),rows=[];
  for(const k of ks){
   if(dist.mixed[k]<=k){rows.push([k,'mixed',dist.mixed[k]]);continue;}
   let far=0;for(let r=k+3;r<=n/2;r++)if(dist.mixed[r]>k+2){far=r;break;}
   if(!far)throw Error('possible opposite cusps '+n+','+k);rows.push([k,'diameter',far]);
  }
  detailed.push({n,L,halfwords:dist.halfwords,pairTests:dist.pairTests,rows});
 }
 const total=direct.length+volume.length+detailed.reduce((s,r)=>s+r.rows.length,0);
 if(total!==2779)throw Error('candidate coverage '+total);return {total,direct,volume,detailed};
}
if(require.main===module)console.log(JSON.stringify(verify()));
module.exports={verify,cyclicDistances};
