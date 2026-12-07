'use strict';
// Exact finite Euler probabilities via a common ordinary denominator.
function need(v,why){if(!v)throw Error(why);}
function gcd(a,b){while(b){const r=a%b;a=b;b=r;}return a;}
function rr(a,b=1n){const d=gcd(a,b);return [a/d,b/d];}
function mul(a,b){return rr(a[0]*b[0],a[1]*b[1]);}
const key=a=>a.join('/'),ps=[2,3,5,7,11,13], es=ps.map(p=>rr(BigInt(p-1),BigInt(p))),D=ps.reduce((a,p)=>a*BigInt(p),1n);
const words=Array.from({length:2**ps.length},(_,m)=>{
 let v=rr(1n),w=1n,den=1n;for(let j=0;j<ps.length;j++){if(m&(1<<j)){v=mul(v,es[j]);den*=BigInt(ps[j]);}else w*=BigInt(ps[j]-1);}return {v,w,m,den};
});
const law=new Map(words.map(z=>[key(z.v),z]));need(law.size===words.length,'rational injectivity');
let nonzero=0,disjoint=0,sharedLabels=0,checksum=0n;
for(let d0=0;d0<625;d0++){
 let pars=d0,r=rr(1n),overlap=true,wa=1n,wb=1n,free=1n;const bits=[];
 for(let j=0;j<ps.length;j++){
  const z=j<4?(pars%5)-2:0;if(j<4)pars=Math.floor(pars/5);bits.push(z);
  for(let i=0;i<Math.abs(z);i++)r=mul(r,z>0?es[j]:[es[j][1],es[j][0]]);
  if(Math.abs(z)>1)overlap=false;
  if(z===1)wa*=BigInt(ps[j]-1);if(z===-1)wb*=BigInt(ps[j]-1);
  if(!z)free*=BigInt(ps[j]);
 }
 let common=0n,ct=0;
 for(const z of words){
  const other=law.get(key(mul(z.v,r)));if(!other)continue;ct++;
  for(let j=0;j<bits.length;j++)need(((other.m>>j)&1)===((z.m>>j)&1)+bits[j],'coordinate equality');
  need(z.w*wb===other.w*wa,'common RN ratio');common+=z.w<other.w?z.w:other.w;
 }
 need(common===(overlap?free*(wa<wb?wa:wb):0n),'exact greatest common mass');
 if(common){nonzero++;sharedLabels+=ct;}else disjoint++;
 checksum=(checksum*1000003n+common)%((1n<<107n)-1n);
}
let removalChecks=0,irrationalChecks=0;
for(const a of words)for(const b of words){
 if(a.m!==b.m){const det=a.v[0]*b.v[1]-a.v[1]*b.v[0],abs=det<0n?-det:det;
  need(abs*a.den*b.den>=a.v[1]*b.v[1],'uniform rational separation');removalChecks++;}
 const scaled=a.v[0]*b.v[1],other=a.v[1]*b.v[0],det2=2n*scaled**2n-other**2n;
 need(det2!==0n,'irrational separation numerator');irrationalChecks++;
}
let shellChecks=0;for(let n=0;n<40;n++){
 let plus=0n,minus=0n;const levels=25;
 for(let j=0;j<levels;j++){const a=(j+n)%2?-1n:1n,w=1n<<BigInt(levels-j-1);plus+=(2n+a)*w;minus+=(2n-a)*w;}
 need(plus+minus===4n*((1n<<BigInt(levels))-1n),'mixed slope');
 need(n%2?plus<minus:plus>minus,'separate oscillation');shellChecks++;
}
console.log(JSON.stringify({finiteWords:words.length,ordinaryDenominator:String(D),testedDilations:625,nonzero,disjoint,sharedLabels,
 commonMassChecksum:String(checksum),removalChecks,irrationalChecks,shellChecks},null,2));
