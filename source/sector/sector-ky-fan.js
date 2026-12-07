'use strict';
const U=10n**9n;
const min=(a,b)=>a<b?a:b,max=(a,b)=>a>b?a:b,up=(x,y)=>x===0n?0n:(x+y-1n)/y;
function sqrtCeil(x){if(x<0n)throw Error('negative square');if(x<=1n)return x;let u=1n<<BigInt(Math.ceil(x.toString(2).length/2));for(;;){const t=(u+x/u)/2n;if(t>=u)return u*u===x?u:u+1n;u=t;}}
function priceAntidiagonal(scale,L,graph){
 const n=scale.length,N=BigInt(n),Q=10n**12n,F=1000001n,G=1000000n;
 const weights=Array(n).fill(0n);for(let i=0;i<n;i++)weights[Math.abs(n-1-2*i)]+=scale[i]**2n;
 const D=N*N*Q*Q;
 function ceilSigned(x,y){return x>=0n?up(x,y):x/y;}
 const funcs=[1,-1,0].map(sign=>(d,k)=>{const j=BigInt(k-d),x=sign?BigInt(sign)*j:(j<0n?-j:j);return ceilSigned(x*weights[d]*U,D);});
 const {best,stats}=graph.maximize(n,L,funcs);
 if(stats.terminals!==1)throw Error('incomplete assignment');
 const [pos,neg,abs]=best,err=up((F*F-G*G)*abs,G*G);
 return {positive:String(pos+err),negative:String(neg+err),absolute:String(up(F*F*abs,G*G)),terminals:stats.terminals};
}
function bottomPrefixes(axes) {
 const even=axes.axes.find(a=>a.parity===1).brackets,odd=axes.axes.find(a=>a.parity===-1).brackets;
 if(even.length!==23||odd.length!==23||even[0][0]>0||even[0][1]<0||even[1][0]<=0||odd[0][0]<=0)throw Error('parity envelope dimensions');
 function sums(lst){const g=[0];for(const [v,w] of lst){if(v<=0||w<v)throw Error('natural interval');g.push(g.at(-1)+v);}return g;}
 return {even:sums(even.slice(1)),odd:sums(odd)};
}
// The first four input pairs are outward true upper/upper/lower/upper bounds as rationals.
function bound(L,v,q,varV,vmin,vmax,anti,natural) {
 const upper=a=>up(a[0]*U,a[1]),lower=a=>a[0]*U/a[1];
 const V=upper(v),Q=upper(q),varPenalty=upper(varV),low=lower(vmin),high=upper(vmax);
 const l=low*low/U,h=up(high*high,U);
 const error=up(V,100000n),cs=min(min(65000000n+BigInt(L)*5000n,37000000n+BigInt(L)*25000n),up(250n*V,1000n)+1000000n+BigInt(L)*5000n)+error;
 const cMinus=min(485000000n,min(up(250n*V,1000n)+343000000n,min(up(500n*V,1000n)+211000000n,up(750n*V,1000n)+90000000n)))+error;
 const S=up(Q*V,U),e=min(S,up(Q*(V+cs),2n*U)),o=min(S,up(Q*(V+cMinus),2n*U));
 const force=(signed)=>up((h+l)*BigInt(signed)+(h-l)*BigInt(anti.absolute),4n*U);
 const pos=force(anti.positive),neg=force(anti.negative);
 let ans=0n;
 for(let i=0;i<=22;i++)for(let j=0;j<=23;j++){
  const a=BigInt(i*(23-i)),b=BigInt(j*(23-j)),den=23n;
  const ss=min(S,e+o),lowerX=max(0n,ss-o),upperX=min(ss,e);
  // When the stationary point is interior, use one Cauchy square root. At an endpoint,
  // compute the two square roots there. Monotonicity on either side determines the case.
  let norm;
  if(!a&&!b)norm=0n;
  else if(ss*a>=lowerX*(a+b)&&ss*a<=upperX*(a+b)) norm=sqrtCeil(up((a+b)*ss*U,den));
  else {const x=ss*a<lowerX*(a+b)?lowerX:upperX;norm=sqrtCeil(up(a*x*U,den))+sqrtCeil(up(b*(ss-x)*U,den));}
  const drift=up(BigInt(Math.abs(i-j))*(i>=j?pos:neg),den);
  const fee=(i?varPenalty:0n)+drift+up(h*norm,U);
  const floor=l*(BigInt(natural.even[i])+BigInt(natural.odd[j]))/(10n**12n);
  ans=max(ans,fee-floor);
 }
 return [ans,U];
}
module.exports={bottomPrefixes,priceAntidiagonal,bound};
