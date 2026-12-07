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
 if(even.length!==24||odd.length!==23||even[0][0]>0||even[0][1]<0||even[1][0]<=0||odd[0][0]<=0)throw Error('parity envelope dimensions');
 function sums(lst){const g=[0];for(const [v,w] of lst){if(v<=0||w<v)throw Error('natural interval');g.push(g.at(-1)+v);}return g;}
 return {even:sums(even.slice(1)),odd:sums(odd)};
}
// The first four input pairs are outward true upper/upper/lower/upper bounds as rationals.
const GRAM=[[-1,35320,0,0,0],[-1,34996,0,0,4],[-1,32349,0,2000,0],[-1,32002,0,2000,4],[-1,31442,0,5000,0],[-1,31276,0,5000,4],[-1,31107,0,9000,0],[-1,31022,0,9000,4],[-1,10759,250000,0,0],[-1,10402,250000,0,4],[-1,9944,250000,2000,0],[-1,10501,250000,2000,4],[-1,9802,250000,5000,0],[-1,10652,250000,5000,4],[-1,9763,250000,9000,0],[-1,10646,250000,9000,4],[-1,9239,500000,0,0],[-1,8917,500000,0,4],[-1,8256,500000,2000,0],[-1,8659,500000,2000,4],[-1,7970,500000,5000,0],[-1,8617,500000,5000,4],[-1,7862,500000,9000,0],[-1,8559,500000,9000,4],[-1,8336,750000,0,0],[-1,8014,750000,0,4],[-1,7256,750000,2000,0],[-1,7485,750000,2000,4],[-1,6857,750000,5000,0],[-1,7338,750000,5000,4],[-1,6701,750000,9000,0],[-1,7258,750000,9000,4],[-1,7614,1000000,0,0],[-1,7274,1000000,0,4],[-1,6462,1000000,2000,0],[-1,6544,1000000,2000,4],[-1,5980,1000000,5000,0],[-1,6318,1000000,5000,4],[-1,5773,1000000,9000,0],[-1,6203,1000000,9000,4],[1,482309,0,0,0],[1,481596,0,0,4],[1,432321,0,2000,0],[1,431609,0,2000,4],[1,374809,0,5000,0],[1,374062,0,5000,4],[1,324057,0,9000,0],[1,323204,0,9000,4],[1,343658,250000,0,0],[1,342889,250000,0,4],[1,290625,250000,2000,0],[1,289848,250000,2000,4],[1,234201,250000,5000,0],[1,233369,250000,5000,4],[1,191162,250000,9000,0],[1,190204,250000,9000,4],[1,212622,500000,0,0],[1,211751,500000,0,4],[1,157143,500000,2000,0],[1,156255,500000,2000,4],[1,108663,500000,5000,0],[1,107647,500000,5000,4],[1,84970,500000,9000,0],[1,83288,500000,9000,4],[1,92719,750000,0,0],[1,91584,750000,0,4],[1,42363,750000,2000,0],[1,39675,750000,2000,4],[1,30857,750000,5000,0],[1,29489,750000,5000,4],[1,27028,750000,9000,0],[1,26066,750000,9000,4],[1,9090,1000000,0,0],[1,7250,1000000,0,4],[1,8394,1000000,2000,0],[1,11096,1000000,2000,4],[1,8329,1000000,5000,0],[1,11199,1000000,5000,4],[1,8308,1000000,9000,0],[1,11228,1000000,9000,4]];
function variance(L,v,s){const V=up(v[0]*U,v[1]);if(V>U)throw Error('variance bound');let t=V;const ce=(a,b)=>a/b+(a%b>0n?1n:0n);for(const [sign,a,b,h,k]of GRAM){if(sign!==s)continue;const cap=BigInt(a+(h+k)*L)*1000n+ce(BigInt(b)*V,1000000n);t=min(t,cap);}const z=ce(V+t,2n);if(z<0n)throw Error('negative block square');return [z,U];}
function bound(L,v,q,varV,vmin,vmax,anti,natural) {
 const upper=a=>up(a[0]*U,a[1]),lower=a=>a[0]*U/a[1];
 const V=upper(v),Q=upper(q),varPenalty=upper(varV),low=lower(vmin),high=upper(vmax);
 const l=low*low/U,h=up(high*high,U);
 const S=up(Q*V,U),e=up(Q*variance(L,v,1)[0],U),o=up(Q*variance(L,v,-1)[0],U);
 const force=(signed)=>up((h+l)*BigInt(signed)+(h-l)*BigInt(anti.absolute),4n*U);
 const pos=force(anti.positive),neg=force(anti.negative);
 let ans=0n;
 for(let i=0;i<=23;i++)for(let j=0;j<=23;j++){
  const a=BigInt(23*i*(24-i)),b=BigInt(24*j*(23-j)),den=552n;
  const ss=min(S,e+o),lowerX=max(0n,ss-o),upperX=min(ss,e);
  // When the stationary point is interior, use one Cauchy square root. At an endpoint,
  // compute the two square roots there. Monotonicity on either side determines the case.
  let norm;
  if(!a&&!b)norm=0n;
  else if(ss*a>=lowerX*(a+b)&&ss*a<=upperX*(a+b)) norm=sqrtCeil(up((a+b)*ss*U,den));
  else {const x=ss*a<lowerX*(a+b)?lowerX:upperX;norm=sqrtCeil(up(a*x*U,den))+sqrtCeil(up(b*(ss-x)*U,den));}
  const drift=up(BigInt(Math.abs(23*i-24*j))*(23*i>=24*j?pos:neg),den);
  const fee=(i?varPenalty:0n)+drift+up(h*norm,U);
  const floor=l*(BigInt(natural.even[i])+BigInt(natural.odd[j]))/(10n**12n);
  ans=max(ans,fee-floor);
 }
 return [ans,U];
}
module.exports={bottomPrefixes,priceAntidiagonal,bound,variance};
