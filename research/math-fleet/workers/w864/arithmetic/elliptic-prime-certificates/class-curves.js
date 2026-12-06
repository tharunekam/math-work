'use strict';
// This numerical step proposes a curve. Acceptance relies exclusively on point multiplications.
const {sqrt,gcd,mod,pow}=require('./search-orders');
function reducedForms(d) {
  const forms=[];
  for(let a=1;3*a*a<=d;a++) for(let b=-a;b<=a;b++){
    if((b*b+d)%(4*a))continue;
    const c=(b*b+d)/(4*a);
    if(a>c||((a===c||a===Math.abs(b))&&b<0)||gcd(gcd(BigInt(a),BigInt(b)),BigInt(c))!==1n)continue;
    forms.push([a,b,c]);
  }
  return forms;
}
function hilbert(d){
  if(d===3)return [0n,1n];if(d===4)return [-1728n,1n];
  const forms=reducedForms(d);
  const magnitudes=forms.map(([a])=>Math.PI*Math.sqrt(d)/a/Math.LN10);
  const digits=Math.ceil(70+2*Math.max(...magnitudes)+magnitudes.reduce((s,v)=>s+v+5,0));
  const S=10n**BigInt(digits);
  const xy=(a,b)=>[a,b],zero=()=>xy(0n,0n),one=()=>xy(S,0n);
  const add=([a,b],[c,e])=>xy(a+c,b+e),sub=([a,b],[c,e])=>xy(a-c,b-e);
  const mul=([a,b],[c,e])=>xy((a*c-b*e)/S,(a*e+b*c)/S);
  const sc=([a,b],k)=>xy(a*k,b*k);
  const div=([a,b],[c,e])=>{let den=c*c+e*e;return xy((a*c+b*e)*S/den,(b*c-a*e)*S/den);};
  function atanInverse(n){let p=S/n,s=0n,sign=1n;
    for(let i=1n;p;i+=2n){s+=sign*(p/i);sign=-sign;p/=n*n;}return s;}
  const pi=16n*atanInverse(5n)-4n*atanInverse(239n);
  function expNegative(x){let t=S,y=S;for(let i=1n;t;i++){t=t*x/(i*S);y+=t;}return S*S/y;}
  function trig(x){let cr=S,si=x,ct=S,st=x;
    for(let i=1n;ct||st;i++){
      ct=-ct*x*x/(S*S*(2n*i-1n)*(2n*i));st=-st*x*x/(S*S*(2n*i)*(2n*i+1n));cr+=ct;si+=st;
    }return xy(cr,si);}
  function invariant(a,b){
    const size=expNegative(pi*sqrt(BigInt(d)*S*S)/(BigInt(a)*S));
    const phase=trig(-pi*BigInt(b)/BigInt(a));
    const q=mul(xy(size,0n),phase);
    let p=q,e4=one(),e6=one();
    for(let k=1;p[0]||p[1];k++){
      let s3=0n,s5=0n;
      for(let j=1;j<=k;j++)if(k%j===0){s3+=BigInt(j)**3n;s5+=BigInt(j)**5n;}
      e4=add(e4,sc(p,240n*s3));e6=sub(e6,sc(p,504n*s5));p=mul(p,q);
    }
    const cube=mul(e4,mul(e4,e4));
    return div(sc(cube,1728n),sub(cube,mul(e6,e6)));
  }
  let poly=[one()];
  for(const [a,b] of forms){
    const j=invariant(a,b),next=Array.from({length:poly.length+1},zero);
    for(let i=0;i<poly.length;i++){next[i+1]=add(next[i+1],poly[i]);next[i]=sub(next[i],mul(poly[i],j));}
    poly=next;
  }
  const abs=n=>n<0n?-n:n;
  return poly.map(([x,y])=>{
    const k=x<0n?-((-x+S/2n)/S):(x+S/2n)/S;
    if(abs(x-k*S)*10000n>S||abs(y)*10000n>S)throw Error('class polynomial rounding '+d);
    return k;
  });
}
function linearRoot(coeff,n){
 const trim=p=>{while(p.length&&!p[p.length-1])p.pop();return p;};
 function monic(p){p=trim(p.slice());if(!p.length)return p;const leading=p[p.length-1];if(leading!==1n){const inv=pow(leading,n-2n,n);p=p.map(x=>x*inv%n);}return p;}
 function rem(a,b){
   a=trim(a.slice());while(a.length>=b.length){const gap=a.length-b.length,key=a[a.length-1];for(let j=0;j<b.length;j++)a[gap+j]=mod(a[gap+j]-key*b[j],n);trim(a);}return a;
 }
 function product(a,b,p){if(!a.length||!b.length)return [];
    const c=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)c[i+j]+=a[i]*b[j];
    return rem(c.map(x=>x%n),p);}
 function half(a,p){let r=[1n];for(let k=(n-1n)/2n;k;k>>=1n,a=product(a,a,p))if(k&1n)r=product(r,a,p);return r;}
 function polyGcd(a,b){for(b=monic(b);b.length;){const c=monic(rem(a,b));a=b;b=c;}return a;}
 let p=monic(coeff.map(x=>mod(x,n)));
 while(p.length>2){
   let g=null;
   for(let t=0n;t<256n;t++){let s=half([t,1n],p);s[0]=mod((s[0]||0n)-1n,n);const f=polyGcd(p,s);if(f.length>1&&f.length<p.length){g=f;break;}}
   if(!g)throw Error('failed modular split');p=g;
 }
 if(p.length!==2)throw Error('empty polynomial');return mod(-p[0],n);
}
module.exports={hilbert,linearRoot,reducedForms};
