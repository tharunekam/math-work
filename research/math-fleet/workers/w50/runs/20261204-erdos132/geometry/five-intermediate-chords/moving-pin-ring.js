'use strict';
// Integral Laurent coefficients in Q(zeta_h), h=1,2,3. Each term has basis 1 or omega with omega^2=-1-omega.
function movingPinRing(h,s=37,p=65521){
 if(![1,2,3].includes(h)||(p-1)%h)throw Error('unsupported torsion order');
 const mod=x=>(x%p+p)%p;
 function pow(x,n){n=(n%(p-1)+p-1)%(p-1);let y=1;while(n){if(n%2)y=mod(y*x);x=mod(x*x);n=Math.floor(n/2);}return y;}
 const primitive=h===3?Array.from({length:p-2},(_,i)=>i+2).find(v=>v!==1&&pow(v,3)===1):h===2?p-1:1;
 const bin=(t,j,c)=>new Map(c?[[2*t+j,c]]:[]),constant=n=>bin(0,0,BigInt(n)),one=constant(1),O=constant(0);
 function inc(a,k,c){const n=(a.get(k)||0n)+c;if(n)a.set(k,n);else a.delete(k);}
 function add(a,b,j=1n){const q=new Map(a);for(const [k,c] of b)inc(q,k,c*j);return q;}
 const sub=(a,b)=>add(a,b,-1n),eq=(a,b)=>!sub(a,b).size;
 function mul(a,b){const q=new Map();for(const [k,c] of a)for(const [l,d] of b){const t=k+l,v=c*d;if((k&1)&&(l&1)){inc(q,t-2,-v);inc(q,t-1,-v);}else inc(q,t,v);}return q;}
 function term(x,j){j=(j%h+h)%h;if(h===1||j===0)return bin(x,0,1n);if(h===2)return bin(x,0,-1n);if(j===1)return bin(x,1,1n);return add(bin(x,0,-1n),bin(x,1,-1n));}
 function ev(a){let b=0;for(const [k,c] of a){const j=k&1;b=mod(b+mod(Number(c%BigInt(p))*pow(s,(k-j)/2))*(j?primitive:1));}return b;}
 const nonsq=Array.from({length:p-2},(_,i)=>i+2).find(a=>pow(a,(p-1)/2)===p-1),roots=new Int32Array(p);roots.fill(-1);
 for(let x=0;x<p;x++)roots[mod(x*x)]=x;
 const ext=(a,b=0)=>mod(a)+p*mod(b),lo=x=>x%p,hi=x=>Math.floor(x/p),addE=(x,y)=>ext(lo(x)+lo(y),hi(x)+hi(y)),subE=(x,y)=>ext(lo(x)-lo(y),hi(x)-hi(y));
 const mulE=(x,y)=>ext(lo(x)*lo(y)+mod(nonsq*hi(x))*hi(y),lo(x)*hi(y)+hi(x)*lo(y));
 const sqrt=a=>roots[a]>=0?ext(roots[a]):ext(0,roots[mod(a*pow(nonsq,-1))]);
 return {p,h,s,primitive,add,sub,mul,eq,term,one,O,constant,ev,mod,pow,ext,addE,subE,mulE,sqrt};
}
module.exports={movingPinRing};
