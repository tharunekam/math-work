'use strict';
// Univariate arithmetic over an odd prime field. Coefficients have increasing degree.
function primeAlgebra(P) {
 const trim=f=>{while(f.length&&!f.at(-1))f.pop();return f;},red=x=>((x%P)+P)%P;
 function pow(a,n){let r=1;while(n){if(n%2)r=r*a%P;a=a*a%P;n=Math.floor(n/2);}return r;}
 const inv=a=>{if(!a)throw Error('zero inverse');return pow(a,P-2);};
 function add(a,b,s=1){return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>red((a[i]||0)+s*(b[i]||0))));}
 const scale=(a,n)=>trim(a.map(x=>red(x*n)));
 function mul(a,b){if(!a.length||!b.length)return [];const z=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)z[i+j]+=a[i]*b[j];return trim(z.map(red));}
 function divmod(a,b){if(!b.length)throw Error('zero divisor');let t=a.slice(),q=Array(Math.max(0,a.length-b.length+1)).fill(0);const v=inv(b.at(-1));while(t.length>=b.length){const j=t.length-b.length,x=t.at(-1)*v%P;q[j]=x;for(let i=0;i<b.length;i++)t[j+i]=red(t[j+i]-x*b[i]);trim(t);}return [q,t];}
 const monic=a=>a.length?scale(a,inv(a.at(-1))):[],rem=(a,m)=>divmod(a,m)[1],quo=(a,m)=>{const [q,r]=divmod(a,m);if(r.length)throw Error('inexact quotient');return q;};
 function gcd(a,b){while(b.length){const r=rem(a,b);a=b;b=r;}return monic(a);}
 function power(a,n,m){let b=rem(a,m),v=[1];n=BigInt(n);while(n){if(n&1n)v=rem(mul(v,b),m);n>>=1n;if(n)b=rem(mul(b,b),m);}return v;}
 function factor(f){
  f=monic(f);if(f.length<=1)return [];if(f.length===2)return [f];if(f.length>P)throw Error('inseparable-power support requires a larger prime');
  const derivative=trim(f.slice(1).map((c,i)=>c*(i+1)%P));let s=quo(f,gcd(f,derivative)),x=[0,1],xp=x.slice(),out=[];
  function equal(h,d){
   if(h.length===d+1){out.push(h);return;}
   const exp=(BigInt(P)**BigInt(d)-1n)/2n;
   for(let n=0;;n++){
    const cand=n<P?[n,1]:(()=>{let k=n,cs=[];while(k){cs.push(k%P);k=Math.floor(k/P);}return cs;})();
    const g=gcd(h,add(power(cand,exp,h),[1],-1));if(g.length>1&&g.length<h.length){equal(g,d);equal(quo(h,g),d);return;}
   }
  }
  for(let d=1;2*d<=s.length-1;d++){xp=power(xp,BigInt(P),s);const g=gcd(s,add(xp,x,-1));if(g.length>1){equal(g,d);s=quo(s,g);if(s.length>1)xp=rem(xp,s);}}
  if(s.length>1)out.push(monic(s));
  return out;
 }
 return {P,red,pow,inv,trim,add,scale,mul,divmod,monic,rem,quo,gcd,power,factor};
}
module.exports={primeAlgebra};
