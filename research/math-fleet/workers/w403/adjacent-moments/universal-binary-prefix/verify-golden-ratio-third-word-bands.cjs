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
 const N=147,de=[],ph=[],G=(x,d)=>Math.max(0,3*(2*x+d)+Math.min(0,x+d));
 for(let i=0;i<N;i++){let q=Q(-BigInt(i||147),21n),a=circle(q),b=circle(mul(Q(3n),q)),f=F(q);de.push(84*b.ones/b.len-84*a.ones/a.len);const row=[];
 for(let j=0;j<N;j++){let z=add(f,Q(BigInt(j),147n)),c=circle(z);if(z[1]===1n&&(i%21!==0||j!==49))throw Error('integer phase');if(z[1]!==1n&&6*c.ones<c.len)throw Error('density');row.push(z[1]===1n?84:84*c.ones/c.len);}ph.push(row);}
 const L=new Uint16Array(N*N),M=new Uint16Array(N*N*N);
 for(let u=0;u<N;u++)for(let v=0;v<N;v++){const b=(v-u+N)%N,off=u*N+v;for(let t=0;t<N;t++)M[off*N+t]=G(ph[u][(-2*b*t%N+N)%N],de[v]);L[off]=M[off*N+u];}
 const S=100000,lo=[61803,50000],hi=[61804,50000],next=[161803,200000];
 const phi=v=>v*v-S*v-S*S;if(phi(161803)>=0||phi(161804)<=0)throw Error('enclosure');
 let D=[new Int32Array(N*N),new Int32Array(N*N)];const points=[];
 for(let stage=1;stage<=10;stage++){const T=[new Int32Array(N*N),new Int32Array(N*N)];T.forEach(a=>a.fill(1e9));let lower=null;
 function record(n,d){if(!lower){lower=[n,d];return;}let x=n*lower[1],y=lower[0]*d;if(!Number.isSafeInteger(x)||!Number.isSafeInteger(y))throw Error('exact range');if(x<y)lower=[n,d];}
 for(let e=0;e<2;e++){const mb=Math.floor((S-hi[0])*lo[e]/S),hup=S+Math.ceil(hi[0]*hi[e]/S),jup=S+hi[e];
 for(let u=0;u<N;u++)for(let v=0;v<N;v++){const ix=u*N+v,off=ix*N;let d0=1e9,d1=1e9;
 for(let t=0;t<N;t++){let value=Math.floor(D[e][t*N+u]*lo[e]/S);d0=Math.min(d0,value);d1=Math.min(d1,value+mb*M[off+t]);}
 record(d0,168*hup);record(d1,168*jup);record(d1+(S-hi[e])*L[ix],336*S);
 for(let h=0;h<2;h++)T[h][ix]=Math.min(T[h][ix],d1+Math.max(0,next[h]-S-hi[e])*L[ix]);}}
 D=T;let r=Q(BigInt(lower[0]),BigInt(lower[1]));points.push(r.join('/'));
 if(stage===10){if(17n*r[0]<r[1])throw Error('ten');}else if(17n*(r[0]*7n*(2n**BigInt(stage))+8n*r[1])<r[1]*7n*(2n**BigInt(stage)))throw Error('short');}
 const x=26n,d=2n**x,loss=(100n+29n*x)**2n*(620n+20n*x)+800n*336n+200n*(40n+29n*x),D0=17n*24n*1000n*2048n;
 if(161803n**29n<=2n**20n*100000n**29n||(D0/17n-D0/24n-D0/1000n-D0/2048n)*800n*d<=D0*loss)throw Error('cutoff');
 return {states:N*N,triples:N**3,ratioChoices:['phi',2],fixedPointScale:S,lowerEndpointFractions:points,universalCredit:'1/17',widthDivisor:20000,cutoff:Number(d)};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
