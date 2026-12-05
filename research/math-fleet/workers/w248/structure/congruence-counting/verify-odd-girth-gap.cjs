'use strict';
const {mul,power,c3}=require('./verify-extremal-first-spheres.cjs');
const Q=10n**15n,al=1348092734578734n,au=al+1n;
const must=(v,msg)=>{if(!v)throw Error(msg);};
const eq=(a,b)=>a.join(',')===b.join(',');
const inv=a=>[a[3],-a[1],-a[2],a[0]],neg=a=>a.map(x=>-x),id=[1n,0n,0n,1n];
function algebra(){
 const lo=[],hi=[];
 for(let k=1;k<=5;k++){
  let l=Q,h=8n*Q;
  while(h-l>1n){const m=(l+h)/2n;if(m*m-BigInt(k)*Q*m<=Q*Q)l=m;else h=m;}
  lo[k]=l;hi[k]=h;
 }
 must(al**4n<lo[3]*Q**3n&&au**4n>hi[3]*Q**3n,'alpha');
 for(const k of [1,2,4])for(const [p,d] of [[21n,21n*BigInt(k+1)-1n],[70n,69n*BigInt(k+1)]]){
  must(hi[k]**p*Q**(d-p)<al**d,'cost '+k);
 }
 must((hi[5]*Q)**70n<lo[4]**70n*al**69n*Q,'ratio propagation');
 for(const [p,d] of [[21n,2n],[70n,8n]]){
  must(83n**p*au**(2n*d)*Q**(4n*p-2n*d)<lo[3]**(4n*p),'matching cost');
 }
 must(704n*Q**22n<al**22n,'explicit interval length');
 const marks={'p':[1n,1n,0n,1n],'m':[1n,-1n,0n,1n],'s':[0n,-1n,1n,0n]};
 const pattern='pppsmmms',M=mul(c3,c3);let conjugator=id;
 for(let i=0;i<8;i++){
  const w=pattern.slice(i)+pattern.slice(0,i),u=neg([...w].reduce((b,t)=>mul(b,marks[t]),id));
  must(eq(u,mul(mul(inv(conjugator),M),conjugator)),'period transport');
  must(u.reduce((s,t)=>s+t*t,0n)<256n,'projector norm');
  conjugator=mul(conjugator,marks[pattern[i]]);
 }
 const g=(a,b)=>b?g(b,a%b):a<0n?-a:a;
 for(let u=-24n;u<=24n;u++)for(let v=-24n;v<=24n;v++){
  const x=[u+3n*v,v,v,u],norm=u*u+3n*u*v-v*v;
  must(eq(mul(x,M),mul(M,x))&&x[0]*x[3]-x[1]*x[2]===norm,'quadratic norm');
  if(g(u,v)===1n)must(norm%2n!==0n,'primitive norm mod two');
 }
 return {periodPhases:8,normSamples:49*49};
}
function oddGirth(n,signed){
 const mod=a=>(a%n+n)%n,key=(a,b,c,d)=>((a*n+b)*n+c)*n+d;
 function idx(a,b,c,d){
  const k=key(a,b,c,d);
  return signed?k:Math.min(k,key(mod(-a),mod(-b),mod(-c),mod(-d)));
 }
 const root=idx(1,0,0,1),dist=new Map([[root,0]]);let now=[root];
 for(let d=0;now.length;d++){
  const next=[];
  for(let k of now){
   const w=k%n;k=Math.floor(k/n);const c=k%n;k=Math.floor(k/n);const b=k%n,a=Math.floor(k/n);
   const ns=[idx(b,mod(-a),w,mod(-c)),idx(mod(-b),a,mod(-w),c),idx(a,mod(a+b),c,mod(c+w)),idx(a,mod(b-a),c,mod(w-c))];
   for(const y of ns){const old=dist.get(y);if(old===d)return 2*d+1;if(old===undefined){dist.set(y,d+1);next.push(y);}}
  }
  now=next;
 }
 return null;
}
function main(){
 const checked=[];
 for(const n of [3,4,5,8,11,17,25,41,63,71,119,205,393]){
  const p=oddGirth(n,false),s=oddGirth(n,true);
  must(n%2?(p<=s&&s<=n&&p%2===1&&s%2===1):p===null&&s===null,'physical parity '+n);
  checked.push([n,p,s]);
 }
 return {constants:algebra(),physicalProjectiveAndSigned:checked};
}
if(require.main===module)console.log(JSON.stringify(main()));
module.exports={main,oddGirth};
