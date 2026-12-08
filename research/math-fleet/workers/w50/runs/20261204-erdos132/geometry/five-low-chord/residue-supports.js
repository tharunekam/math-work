'use strict';
function smallPrimePolynomials(p) {
 const mod=n=>(n%p+p)%p,trim=a=>{let n=a.length;while(n&&!a[n-1])n--;return a.slice(0,n);};
 function inv(x){let a=x,n=p-2,v=1;while(n){if(n%2)v=mod(v*a);n=Math.floor(n/2);a=mod(a*a);}return v;}
 const monic=a=>{a=trim(a);if(!a.length)return a;const v=inv(a.at(-1));return a.map(x=>mod(v*x));};
 function rem(a,b,quo=false){a=trim(a);const q=[];if(!b.length)throw Error('zero modular divisor');const iv=inv(b.at(-1));
  while(a.length>=b.length){const n=a.length-b.length,v=mod(a.at(-1)*iv);q[n]=v;for(let i=0;i<b.length;i++)a[i+n]=mod(a[i+n]-v*b[i]);a=trim(a);}
  if(quo&&a.length)throw Error('bad quotient');return quo?Array.from({length:q.length},(_,i)=>q[i]||0):a;
 }
 function gcd(a,b){while(b.length){const r=rem(a,b);a=b;b=r;}return monic(a);}
 const sub=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]||0)-(b[i]||0))));
 function mult(a,b,f){if(!a.length||!b.length)return [];const v=Array(a.length+b.length-1).fill(0);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]=mod(v[i+j]+a[i]*b[j]);return rem(v,f);}
 function pow(a,n,f){let v=[1];while(n){if(n%2n)v=mult(v,a,f);a=mult(a,a,f);n/=2n;}return v;}
 function factor(f){f=monic(f);if(f.length<2)throw Error('constant support');f=rem(f,gcd(f,trim(f.slice(1).map((v,i)=>mod((i+1)*v)))),true);const out=[];
  function rec(g){g=monic(g);if(g.length===2){out.push(g);return;}const n=g.length-1,x=[0,1];
   for(let d=1;d<=Math.floor(n/2);d++){const h=gcd(g,sub(pow(x,BigInt(p)**BigInt(d),g),x));
    if(h.length<=1)continue;
    if(h.length<g.length){rec(h);rec(rem(g,h,true));return;}
    for(let a=0;a<p;a++){const t=gcd(g,sub(pow([a,1],(BigInt(p)**BigInt(d)-1n)/2n,g),[1]));
     if(t.length>1&&t.length<g.length){rec(t);rec(rem(g,t,true));return;}
    }
    throw Error('cannot split small support');
   }out.push(g);
  }rec(f);return out;
 }
 return {mod,trim,monic,rem,gcd,factor};
}
function hostResidueChart(M) {
 const p=M.prime,A=smallPrimePolynomials(p),red=a=>Number((a.reduceRight((s,v)=>s*BigInt(M.u)+v,0n)%BigInt(p)+BigInt(p))%BigInt(p)),cache=new WeakMap();
 function poly(f){if(!cache.has(f))cache.set(f,A.trim(f.map(red)));return cache.get(f);}
 return {p,A,poly,red};
}
module.exports={smallPrimePolynomials,hostResidueChart};
