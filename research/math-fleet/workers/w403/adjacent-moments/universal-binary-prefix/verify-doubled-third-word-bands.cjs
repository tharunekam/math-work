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
 const den=168*64;let D=new Int32Array(N*N),floors=[];for(let stage=1;stage<=3;stage++){let T=new Int32Array(N*N);T.fill(1e9);let mins=[Infinity,Infinity,Infinity,Infinity];for(let u=0;u<N;u++)for(let v=0;v<N;v++){const ix=u*N+v;let d0=1e9,d1=1e9;for(let t=0;t<N;t++){const val=D[t*N+u]/2;if(!Number.isInteger(val))throw Error('fraction');d0=Math.min(d0,val);d1=Math.min(d1,val+16*M[ix*N+t]);}
 T[ix]=d1+32*L[ix];mins[0]=Math.min(mins[0],d0);mins[1]=Math.min(mins[1],d0);mins[2]=Math.min(mins[2],d1);mins[3]=Math.min(mins[3],T[ix]);}
 floors.push(mins.map((s,i)=>Q(BigInt(4*s),BigInt(den*[4,5,6,8][i])).join('/')));D=T;}
 if(floors[2].join(',')!=='3/28,3/35,13/84,9/56')throw Error('terminal');const d=2n**26n;const head=3n*24n*50n*128n-35n*50n*128n-35n*24n*128n-35n*24n*50n;
 if(d*head<=35n*24n*50n*128n*(900n*1120n+336n))throw Error('width');
 return {phaseClasses:N*N,transitions:N**3,stages:floors,credit:'3/35',explicitWidthDivisor:1000,cutoff:Number(d)};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
