'use strict';
const bits=104n,S=1n<<bits,minimum=(a,b)=>a<b?a:b,maximum=(a,b)=>a>b?a:b;
const point=n=>{const v=BigInt(n)*S;return [v,v]};
const fromRoot=(l,h,unit)=>[BigInt(l)*(S/unit),BigInt(h)*(S/unit)];
const plus=(a,b)=>[a[0]+b[0],a[1]+b[1]],minus=(a,b)=>[a[0]-b[1],a[1]-b[0]];
function times(a,b){const xs=[a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]];return [xs.reduce(minimum)>>bits,-((-xs.reduce(maximum))>>bits)]}
function floor(a,b){if(b<0n)return floor(-a,-b);return a>=0n?a/b:-((-a+b-1n)/b)}
function over(a,b){if(b[0]<=0n&&b[1]>=0n)throw Error('zero divisor');const l=[],h=[];for(const x of a)for(const y of b){l.push(floor(x*S,y));h.push(-floor(-x*S,y))}return [l.reduce(minimum),h.reduce(maximum)]}
function isqrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));while(true){const y=(x+n/x)/2n;if(y>=x)return x;x=y}}
function sqrt(a){const lo=maximum(a[0],0n)*S,hi=maximum(a[1],0n)*S,j=isqrt(hi);return [isqrt(lo),j*j===hi?j:j+1n]}
const zero=a=>a[0]<=0n&&a[1]>=0n,overlap=(a,b)=>a[0]<=b[1]&&b[0]<=a[1];
function polynomial(p,t){let a=point(0);for(let i=p.length-1;i>=0;i--)a=plus(times(a,t),point(p[i]));return a}
module.exports={bits,S,point,fromRoot,plus,minus,times,over,sqrt,zero,overlap,polynomial};
