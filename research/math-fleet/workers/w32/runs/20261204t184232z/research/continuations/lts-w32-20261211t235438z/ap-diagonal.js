function experiment(){
const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
function triple(start){let p=start+((1-start%4+4)%4);for(;p<2*start;p+=4)if(prime(p))for(let t=4;p+2*t<2*start;t+=4)if(prime(p+t)&&prime(p+2*t))return [p,p+t,p+2*t];throw Error("no triple")}
const blocks=[[5,17,29],... [1000,100000,10000000].map(triple)];
function ctrl(ps){let set=new Set(ps);return ps.map((p,i)=>{if(i%3!==2)return p;let q=p+4;while(set.has(q)||!prime(q))q+=4;set.add(q);return q})}
function data(ps){const Q=ps.reduce((a,p)=>a*BigInt(p),1n),w=ps.map(p=>Q/BigInt(p)),g=ps.length;
const all=Array.from({length:2**g},(_,k)=>k),xy=[[],[]],uv=[[],[]];
for(let c=0;c<2;c++)for(const k of all){let x=0n,y=0n;for(let i=0;i<g;i++){let b=BigInt((k>>i)&1),t=(i+c)%2===0?b:1n-b;x+=w[i]*b;y+=w[i]*t}xy[c].push([x,y]);uv[c].push([x+y,x-y])}
return {Q,w,xy,uv,g,all}}
function audit(ps,A,B,ap){const {Q,w,xy,uv,g,all}=data(ps),P=new Set(),P2=new Set();let checks=0, max=0n, gcd=0n;const gcd2=(a,b)=>b?gcd2(b,a%b):a;
for(const i of A)for(const j of B){const [x,y]=xy[0][i],[u,v]=xy[1][j],D=(x-u)**2n+(y-v)**2n;const [a,b]=uv[0][i],[c,d]=uv[1][j],N=(a-c)**2n+(b-d)**2n;if(N!==2n*D||D===0n)throw Error("norm");P.add(D.toString());P2.add((N/2n).toString());for(let k=0;k<g;k++){if((D-w[k]**2n)%BigInt(ps[k])!==0n)throw Error("residue");checks++}gcd=gcd2(gcd,D);if(D>max)max=D}
if(P.size!==P2.size||[...P].some(x=>!P2.has(x)))throw Error("palette");
let witness=0;
if(ap)for(let t=0;t<g;t+=3){const [p,q,r]=ps.slice(t,t+3);if(p+r!==2*q)throw Error("AP");const co=[[0,1,-2],[1,0,1],[-2,1,0]];for(let i=0;i<3;i++){let v=0n;for(let j=0;j<3;j++)if(i!==j)v+=BigInt(co[i][j])*Q/(BigInt(ps[t+i])*BigInt(ps[t+j]));if(v%BigInt(ps[t+i]))throw Error("witness");witness++}}
let full=null;if(A.length===all.length&&B.length===all.length){const S=new Set(all.map(k=>w.reduce((a,v,i)=>a+v*BigInt((k>>i&1)?1:-1),0n)**2n).map(String));if(S.size!==all.length/2)throw Error("square size");const values=[...S].map(BigInt),ss=new Set();for(let i=0;i<values.length;i++)for(let j=i;j<values.length;j++)ss.add(((values[i]+values[j])/2n).toString());if(ss.size!==P.size||[...ss].some(x=>!P.has(x)))throw Error("full sumset");if(P.size<all.length-1)throw Error("lower bound");full={signedSquareCount:S.size,unorderedPairs:S.size*(S.size+1)/2,duplicateExcess:S.size*(S.size+1)/2-P.size}}
return {n:A.length,g,K:P.size,rawGcd:gcd.toString(),maxSquaredDistance:max.toString(),edges:A.length*B.length,residueChecks:checks,relationWitnessRows:witness,full}}
function optimize(ps,n,seed){const {xy,all}=data(ps);let state=seed>>>0;function rand(m){state^=state<<13;state^=state>>>17;state^=state<<5;return(state>>>0)%m}
function draw(){const a=all.slice();for(let i=a.length-1;i>0;i--){const j=rand(i+1);[a[i],a[j]]=[a[j],a[i]]}return a.slice(0,n)}
const A=draw(),B=draw(),hist=new Map();
function ds(i,j){const [x,y]=xy[0][i],[u,v]=xy[1][j];return ((x-u)**2n+(y-v)**2n).toString()}
function inc(k){hist.set(k,(hist.get(k)||0)+1)}
function dec(k){let c=hist.get(k);if(c===1)hist.delete(k);else hist.set(k,c-1)}
for(const i of A)for(const j of B)inc(ds(i,j));const initial=hist.size;let accepted=0;
for(let t=0;t<1000;t++){const side=rand(2),L=side?B:A,R=side?A:B,i=rand(n),next=rand(all.length);if(L.includes(next))continue;const old=L[i],size=hist.size,ol=R.map(j=>side?ds(j,old):ds(old,j)),ne=R.map(j=>side?ds(j,next):ds(next,j));ol.forEach(dec);ne.forEach(inc);if(hist.size<=size){L[i]=next;accepted++}else{ne.forEach(dec);ol.forEach(inc)}}
return {A,B,initial,final:hist.size,accepted}}
const results=[];for(let b=1;b<=3;b++){const ps=blocks.slice(0,b).flat(),a=data(ps).all;results.push({kind:"full",ps,controlPrimes:ctrl(ps),actual:audit(ps,a,a,true),control:audit(ctrl(ps),a,a,false)})}
for(const [b,n] of [[3,32],[3,64],[3,128],[4,64],[4,128]]){const ps=blocks.slice(0,b).flat(),o=optimize(ps,n,100+b*200+n);const actual=audit(ps,o.A,o.B,true);if(actual.K!==o.final)throw Error("optimizer");results.push({kind:"sparse",ps,controlPrimes:ctrl(ps),...o,actual,control:audit(ctrl(ps),o.A,o.B,false)})}
return {blocks,results}}
console.log(JSON.stringify(experiment(),null,2));
