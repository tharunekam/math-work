'use strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;function Q(n,d=1n){if(d<0n){n=-n;d=-d;}const t=gcd(n,d);return[n/t,d/t]}const add=(a,b)=>Q(a[0]*b[1]+b[0]*a[1],a[1]*b[1]),mul=(a,b)=>Q(a[0]*b[0],a[1]*b[1]);function cycle(v){let [n,d]=v,seen=new Map(),seq=[];while(!seen.has(n)){seen.set(n,seq.length);const b=Number(n&1n);seq.push(b);n=(n-BigInt(b)*d)/2n;}const k=seen.get(n),body=seq.slice(k);return{pre:seq.slice(0,k),body,ones:body.reduce((a,b)=>a+b,0),len:body.length,dens:body.reduce((a,b)=>a+b,0)/body.length};}function spr(v){const {pre,body}=cycle(v);const sum=s=>s.reduceRight((a,b)=>4n*a+BigInt(b),0n);return add(Q(sum(pre)),Q((4n**BigInt(pre.length))*sum(body),1n-4n**BigInt(body.length)));}function F(v){return add(add(mul(Q(-3n),mul(v,v)),mul(Q(-6n),spr(v))),spr(mul(Q(3n),v)));}function row(w){let x=Q(BigInt(-w),21n),x3=mul(Q(3n),x),fx=F(x),a=cycle(x),b=cycle(x3),c=cycle(fx);return{w,fx:fx.join('/'),a:[a.ones,a.len],b:[b.ones,b.len],c:[c.ones,c.len],delta:b.dens-a.dens,gain:(b.dens-a.dens)*2+c.dens*3};}

function Wbits(d,X,R,power){const mod=1n<<BigInt(power),mask=mod-1n;let e=[1n];for(let i=0;i<R;i++)if((X>>i)&1){const w=1n<<BigInt(R+i);e.push(0n);for(let j=e.length-1;j;j--)e[j]=(e[j]+w*e[j-1])&mask;}let f=1n,z=0n;for(let j=0;j<e.length;j++){z=(z+f*e[j])&mask;f*=BigInt(d+j);}return z}
function wordOut(X,R,k){const power=(k+1)*R,mask=(1n<<BigInt(power))-1n,M=2**R;let N=Wbits(3,X,R,power),V=[1n],f=[1n];for(let j=1;j<k+2;j++)f.push(f[j-1]*BigInt(j));let z=0n,words=Array(k).fill(0);for(let i=R;i<power;i++){let total=0n;for(let j=0;j<V.length;j++)total+=f[j]*V[j];if(((N-total)>>BigInt(i))&1n){let bi=1n<<BigInt(i);V.push(0n);if(V.length>k+1)V.length=k+1;for(let j=V.length-1;j;j--)V[j]=(V[j]+bi*V[j-1])&mask;words[Math.floor(i/R)-1]+=2**(i%R);}}return words}
function summarize(R,k){let all=[];const M=2**R;for(let x=1;x<M;x+=2)all.push([x,...wordOut(x,R,k)]);return all;}

function assert(c,s){if(!c)throw Error(s);}
function modQ(v,M){let [n,d]=v,inv=1n;for(let i=0;i<8;i++)inv=(inv*(2n-d*inv))&(M-1n);return (n*inv)&(M-1n);}
function proveTable(){
let maximumDen=1n,mind=null,rows=[],counts={};
for(let w=1;w<=147;w++){
  const x=Q(-BigInt(w),21n),three=mul(Q(3n),x),fx=F(x),cx=cycle(x),cy=cycle(three),cv=cycle(fx);
  assert(28665n%fx[1]===0n&&fx[1]>1n&&cx.len<=6&&cy.len<=6&&cv.len<=84,"period");
  maximumDen=fx[1]>maximumDen?fx[1]:maximumDen;
  const diff=add(Q(BigInt(cy.ones),BigInt(cy.len)),Q(-BigInt(cx.ones),BigInt(cx.len)));
  const gain=add(mul(Q(2n),diff[0]<0n?diff:Q(0n)),Q(BigInt(3*cv.ones),BigInt(cv.len)));
  if(mind===null||gain[0]*mind[1]<mind[0]*gain[1])mind=gain;
  assert(4n*gain[0]>=3n*gain[1],"area coefficient");
  const key=[cx.ones+"/"+cx.len,cy.ones+"/"+cy.len,cv.ones+"/"+cv.len].join(",");counts[key]=(counts[key]||0)+1;
  const shifted=F(Q(-BigInt(w+147),21n));assert(add(fx,Q(-shifted[0],shifted[1]))[1]===1n,"period in w");
  rows.push([w,fx[0].toString(),fx[1].toString(),key,gain.join("/")]);
}return{classes:rows.length,leastAreaCoefficient:mind.join("/"),greatestDenominator:maximumDen.toString(),densityClasses:counts};}
function check(){
const table=proveTable();let checked=0,bandChecks=0,largestR=0;const Cseen=new Set();
for(let R=8;R<=22;R++){const M=2**R;for(let s=Math.max(5,Math.ceil(R/2));s<R-1;s++){
 const d=R-s-1,t=2*s-R,N=2**d;
 for(let a=1;21+3*(2**s)*a<M;a+=2){const w=(-21*a)&(N-1),C=(21*a+w)/N;
   assert(w%2===1&&C>=1&&C<=14,"ray cap");Cseen.add(C);
   const x=7+2**s*a,[y,z,v]=wordOut(x,R,3);
   assert(y===3*x&&z===2**(s+1)*w,"raw y,z");
   const fa=F(Q(BigInt(a)));assert(fa[1]===1n,"integer F on positive a");
   const rhs=(96n-BigInt(C)+(1n<<BigInt(t))*fa[0]-(1n<<BigInt(s))*BigInt(672*a+84*w))&BigInt(M-1);
   assert(rhs===BigInt(v),"raw third");
   const rational=add(F(Q(-BigInt(w),21n)),Q(BigInt(Math.floor((96-C)/2**t))));
   assert(((BigInt(v)>>BigInt(t))&BigInt(N-1))===modQ(rational,BigInt(N)),"third band");checked++;largestR=R;
 }}}
for(let d=4096;d<=150000;d++){
  // At R>=2d+2 the claimed uniform surplus pays (d+5) log2(d+5).
  assert((2*d+2)*(3*d/4-12*Math.floor(d/24)-402)>(d+5)*Math.log2(d+5),"rounding");
  bandChecks++;
}
return{...table,rawThirdWordsChecked:checked,largestRawR:largestR,observedCarries:[...Cseen].sort((a,b)=>a-b),roundedMarginChecks:bandChecks};}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(check(),null,2));
