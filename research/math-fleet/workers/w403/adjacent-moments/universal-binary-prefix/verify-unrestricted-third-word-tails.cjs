'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
function Q(n,d=1n){if(d<0n){n=-n;d=-d;}const t=gcd(n,d);return[n/t,d/t];}
const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);
function circle(x){let [n,d]=x,states=new Map(),bits=[];while(!states.has(n)){states.set(n,bits.length);let c=n&1n;bits.push(Number(c));n=(n-c*d)/2n;}let p=states.get(n),pre=bits.slice(0,p),body=bits.slice(p);return {pre,body,ones:body.reduce((a,b)=>a+b,0),len:body.length};}
function Sigma(x){const {pre,body}=circle(x),poly=a=>a.reduceRight((x,b)=>4n*x+BigInt(b),0n);return add(Q(poly(pre)),Q(4n**BigInt(pre.length)*poly(body),1n-4n**BigInt(body.length)));}
function F(x){return add(add(mul(Q(-3n),mul(x,x)),mul(Q(-6n),Sigma(x))),Sigma(mul(Q(3n),x)));}
function inv(a,t){let z=1n;for(let l=1;l<t;l*=2)z=BigInt.asUintN(Math.min(t,2*l),z*(2n-a*z));return z;}
function power(x,t){return BigInt.asUintN(t,x[0]*inv(x[1],t));}
function pc(x){let n=0;while(x){x&=x-1n;n++;}return n;}

function run(){
 let phases=[],fullMin=null,fullDenom=new Set(),maxPref=0;
 function rat(a,b){return Number(a)/Number(b);}
 function profile(q){let x=circle(q),y=circle(mul(Q(3n),q)),f=F(q),z=circle(f);const D=BigInt(x.len*y.len*z.len),dd=BigInt(y.ones)*D/BigInt(y.len)-BigInt(x.ones)*D/BigInt(x.len),rr=BigInt(z.ones)*D/BigInt(z.len);
 if(2n*rr+dd<0n)throw Error('negative radial slope');const C=Q(3n*(2n*rr+dd)+(rr+dd<0n?rr+dd:0n),2n*D);return {f,C,x,y,z};}
 for(let w=1;w<=147;w++){let {f,C}=profile(Q(-BigInt(w),21n));if(f[1]===1n||28665n%f[1]||7n*C[0]<8n*C[1])throw Error('full phase '+w);fullDenom.add(Number(f[1]));if(fullMin===null||C[0]*fullMin[1]<fullMin[0]*C[1])fullMin=C;}
 for(let r=1;r<=5;r++){const x=Q(1n,21n*(2n**BigInt(r)-1n)),a=profile(x);if(5n*a.C[0]<6n*a.C[1]||a.z.len>13020)throw Error('initial density');for(let c=0;c<=96;c++){// adding an integer never changes the direction of a noninteger ultimately-periodic word.
 let n=a.f[0]+BigInt(c)*a.f[1];let bound=(n<0n?-n:n).toString(2).length+1;maxPref=Math.max(maxPref,bound);if(bound>200)throw Error('initial cutoff');}
 phases.push({r,input:[a.x.ones,a.x.len],triple:[a.y.ones,a.y.len],third:[a.z.ones,a.z.len],minimumCredit:a.C.join('/')});}
 const pair=profile(Q(-1n,21n));if(pair.C.join('/')!=='41/28')throw Error('single-low');
 let checks=0;for(let a=0;a<32768;a++){let x=BigInt(a),y=3n*x;let prev=false;
 for(let i=0;i<=16;i++){const k=BigInt(i),loss=((x>>k)&1n)>((y>>k)&1n);if(prev&&loss)throw Error('adjacent positive losses');prev=loss;checks++;}}
 let finiteChecks=0;for(const r of [1,2,3,4,5])for(let k=1;k<=11;k++){const M=2n**BigInt(r),w=(M**BigInt(k)-1n)/(M-1n),q=Q(-w,21n),qq=Q(1n,21n*(M-1n));let b=r*k,f=F(q),f0=F(qq);
 if(power(q,b)!==power(qq,b)||power(f,b)!==power(f0,b))throw Error('finite truncation');finiteChecks++;}
 let R=2n**26n;if(R/10n-150000n<=100n)throw Error('large cutoff');
 return {fullStates:147,fullDenominators:[...fullDenom].sort((a,b)=>a-b),minimumFullCredit:fullMin.join('/'),initialPhases:phases,maxInitialNumeratorBitBound:maxPref,finitePrefixTests:finiteChecks,rawDigitAdjacencyTests:checks,allHeightProgressionSteps:[1,2,3,4,5],largeCutoff:Number(R)};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
