import {readFileSync} from 'node:fs';
import {sqrt,gcd} from './higher-affine-parameter-kernel.mjs';
function polynomialClassifier(u,v,m,audit=false){
 const rat=(n,d=1n)=>{if(!d)throw Error('zero denominator');if(d<0n){n=-n;d=-d;}const g=gcd(n<0n?-n:n,d);return [n/g,d/g];};
 const I=n=>rat(BigInt(n)),Z=I(0),U=I(1),plus=(a,b)=>rat(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),neg=a=>[-a[0],a[1]],sub=(a,b)=>plus(a,neg(b)),mul=(a,b)=>rat(a[0]*b[0],a[1]*b[1]),div=(a,b)=>rat(a[0]*b[1],a[1]*b[0]),sq=a=>mul(a,a),is0=a=>a[0]===0n,eq=(a,b)=>a[0]===b[0]&&a[1]===b[1],key=a=>a[0]+'/'+a[1],sum=a=>a.reduce(plus,Z),trim=a=>{while(a.length>1&&is0(a.at(-1)))a.pop();return a;};
 const pa=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>plus(a[i]||Z,b[i]||Z))),sc=(a,c)=>trim(a.map(x=>mul(x,c))),pm=(a,b)=>{const r=Array.from({length:a.length+b.length-1},()=>Z);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)r[i+j]=plus(r[i+j],mul(a[i],b[j]));return trim(r);};
 const atRoot=(p,x)=>p.reduceRight((a,b)=>plus(b,mul(a,x)),Z),divideOnce=(p,x)=>{const q=Array(p.length-1);q[q.length-1]=p.at(-1);for(let i=q.length-2;i>=0;i--)q[i]=plus(p[i+1],mul(x,q[i+1]));if(!is0(plus(p[0],mul(x,q[0]))))throw Error('remainder');return trim(q);};
 const qsqrt=x=>{if(x[0]<0n)return null;const a=sqrt(x[0]),b=sqrt(x[1]);return a*a===x[0]&&b*b===x[1]?rat(a,b):null;};
 const squareUpToScalar=p=>{if((p.length-1)%2)return false;const a=sc(p,div(U,p.at(-1))).reverse(),n=(a.length-1)/2,b=[U];for(let i=1;i<=n;i++){let t=Z;for(let j=1;j<i;j++)t=plus(t,mul(b[j],b[i-j]));b.push(div(sub(a[i],t),I(2)));}const q=pm(b,b);return a.every((x,i)=>eq(x,q[i]||Z));};
 const r=rat(BigInt(u),BigInt(v)),k=div(plus(r,U),sub(r,U)),h=div(plus(r,U),I(2)),R=sq(r),zeroB=sub(k,U),toA=b=>div(sub(b,zeroB),k),A=[Z,U],B=[zeroB,k],C=pa(pa(A,B),sc(pm(A,B),R)),invneg=x=>div(I(-1),x);
 const rb1=invneg(h),rb2=div(I(2),r),branch=[toA(rb1),toA(rb2)],unique=a=>[...new Map(a.map(k=>[key(k),k])).values()];
 const aRoots=unique([I(-1),invneg(h),invneg(R),...branch]),bRoots=unique([I(-1),zeroB,invneg(R),rb1,rb2]);
 const ad=aRoots.map(invneg),bd=bRoots.map(invneg),candidates=new Map;
 function enter(P){P=trim(P);if(P.length<2||P.at(-1)[0]<=0n)return;candidates.set(P.map(key).join(','),P);}
 function fixed(ds){let p=[U];for(const d of ds)p=pm(p,[U,d]);return p.slice(1);}
 function special(d,e){return fixed([d,e,e]);}
 for(let i=0;i<ad.length;i++)for(let j=0;j<i;j++){enter(fixed([ad[i],ad[j]]));for(let l=0;l<j;l++)enter(fixed([ad[i],ad[j],ad[l]]));}
 let roots=0;
 for(const d of [Z,...ad])for(const dp of bd){const x=toA(invneg(dp));if(is0(x)){enter(special(d,div(sub(dp,d),I(2))));continue;}
  const res=plus(U,mul(d,x)),value=plus(U,mul(dp,x));if(is0(res)){if(is0(value)){if(!eq(d,U)||!eq(dp,U))throw Error('unexpected shared root');
   enter(special(U,mul(I(2),plus(r,U))));}continue;}
  const z=qsqrt(div(value,res));if(!z)continue;roots++;for(const zz of [z,neg(z)])enter(special(d,div(sub(zz,U),x)));
 }
 // The alternative in which 1+BQ is a square or has three odd linear factors is handled explicitly.
 for(let i=0;i<bd.length;i++)for(let j=0;j<i;j++){const addKnown=ds=>{const p=fixed(ds);let t=[Z];for(const coef of [...p].reverse())t=pa(pm(t,B),[coef]);enter(t);};
  addKnown([bd[i],bd[j]]);for(let l=0;l<j;l++)addKnown([bd[i],bd[j],bd[l]]);}
 const survivors=[],audits={};
 for(const p of candidates.values()){let f=[U];for(const x of [A,B,C])f=pm(f,pa([U],pm(p,x)));const removed=[];for(const x of branch){let e=0;while(f.length>1&&is0(atRoot(f,x))){f=divideOnce(f,x);e++;}removed.push(e);}
  const exact=squareUpToScalar(f);if(audit){const prime=modularControl(u,v,p,branch,exact);audits[prime]=(audits[prime]||0)+1;}if(exact)survivors.push({coefficients:p.map(key),branchMultiplicities:removed});}
 return {u,v,m,candidates:candidates.size,rationalRoots:roots,survivors,audits};}function modularControl(u,v,pcoef,branch,exact){
 const primes=[1009,1013,1019,1021,1031,1033,1039,1049,1051,1061];
 for(const p of primes){const P=BigInt(p),mod=x=>(x%p+p)%p;
  function power(a,n){let r=1;while(n){if(n%2)r=r*a%p;a=a*a%p;n=Math.floor(n/2);}return r;}
  const reduce=z=>{const d=Number(z[1]%P);if(!d)return null;return mod(Number(z[0]%P)*power(d,p-2));};
  const h=pcoef.map(reduce),s=branch.map(reduce),vmod=v%p;
  if(!vmod||h.some(x=>x===null)||s.some(x=>x===null)||s[0]===s[1])continue;const r=u%p*power(vmod,p-2)%p;if(r===1)continue;const k=(r+1)*power(mod(r-1),p-2)%p,rs=r*r%p;
  const ok=new Uint8Array(p);for(let i=1;i<p;i++)ok[i*i%p]=1;let possibilities=255;
  for(let x=0;x<p&&possibilities;x++){const B=mod(k*x+k-1),C=mod(x+B+x*B%p*rs),Q=h.reduceRight((a,b)=>(a*x+b)%p,0),F=(1+x*Q)%p*((1+B*Q)%p)%p*((1+C*Q)%p)%p;
   const b0=mod(x-s[0]),b1=mod(x-s[1]);if(!F||!b0||!b1)continue;
   const f=1-ok[F],j=1-ok[b0],t=1-ok[b1];for(let e=0;e<8;e++)if((possibilities>>e&1)&&((e&1)^((e>>1&1)*j)^((e>>2&1)*t))!==f)possibilities&=~(1<<e);}
  if(!possibilities){if(exact)throw Error('false modular exclusion');return p;}
  if(exact)return 0;
 }throw Error('no finite-field exclusion');}
const pencils=JSON.parse(readFileSync(new URL('./higher-affine-all-result.json',import.meta.url),'utf8')).good;
console.log(JSON.stringify(pencils.map(z=>polynomialClassifier(z.u,z.v,z.m,true))));
