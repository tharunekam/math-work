import {readFileSync} from 'node:fs';
const Z=BigInt,abs=x=>x<0n?-x:x;
function gcd(x,y){x=abs(x);y=abs(y);while(y){[x,y]=[y,x%y]}return x}
function lcm(x,y){return x/gcd(x,y)*y}
function R(x,y=1n){if(!y)throw Error('infinity');if(y<0n){x=-x;y=-y}let d=gcd(x,y);return [x/d,y/d]}
function add(a,b){return R(a[0]*b[1]+a[1]*b[0],a[1]*b[1])}function mul(a,b){return R(a[0]*b[0],a[1]*b[1])}function sub(a,b){return R(a[0]*b[1]-a[1]*b[0],a[1]*b[1])}function div(a,b){return R(a[0]*b[1],a[1]*b[0])}function neg(a){return [-a[0],a[1]]}function cmp(a,b){let t=a[0]*b[1]-a[1]*b[0];return t<0n?-1:t>0n?1:0}function sq(a){return [a[0]*a[0],a[1]*a[1]]}
const zero=R(0n),one=R(1n);function root(n){if(n<2n)return n;let x=1n<<Z((n.toString(2).length+1)>>1);for(;;){let y=(x+n/x)>>1n;if(y>=x)return x;x=y}}
function invertHuffIndices(Amax,Bmax,K,firstA=1,lastA=Amax){
 const gcd=(a,b)=>b?gcd(b,a%b):a;
 function fac(x,m=new Map){for(let p=2;p*p<=x;p++)while(x%p===0){x/=p;m.set(p,(m.get(p)||0)+1);}if(x>1)m.set(x,(m.get(x)||0)+1);return m;}
 const factK=Array.from({length:K+1},(_,k)=>k?fac(k):null);
 let models=0,visits=0,maxD=0,multi=[],hist={};
 for(let A=firstA;A<=lastA;A++)for(let v=1;v<=Bmax;v++){const B=-v,base=fac(4*A*(A-B)),g=gcd(A,v),map=new Map;
 for(let k=1;k<=K;k++){const k2=k*k,facC=new Map(base);for(const [p,a]of factK[k])facC.set(p,(facC.get(p)||0)+4*a);
 const total=4*A*(A-B)*k2*k2;if(!Number.isSafeInteger(total))throw Error('inverse factor range');const partial=[1];
 for(const [p,a]of facC){const n=partial.length;let z=1;for(let j=1;j<=a;j++){z*=p;for(let l=0;l<n;l++){const u=partial[l]*z;if(u<=Math.sqrt(total))partial.push(u);}}}
 for(const u of partial){visits++;const w=total/u;if((u+w)%2)continue;const D=(u+w)/2-(2*A-B)*k2;if(D<=0||gcd(g,D)>1)continue;
 if(!map.has(D))map.set(D,[]);map.get(D).push([k,(w-u)/2]);maxD=Math.max(maxD,D);}
 }
 models+=map.size;for(const [D,kt]of map){hist[kt.length]=(hist[kt.length]||0)+1;if(kt.length>=2)multi.push({A,B,D,kt});}
 }
 return{Amax,Bmax,K,firstA,lastA,models,visits,maxD,hist,multi};}function allMixedHuffIndices(A,B,D){
 if(A<=0||B>=0||D<=0)throw Error('mixed sign data');
 const f=new Map;function factor(a,m){for(let p=2;p*p<=a;p+=p===2?1:2)while(a%p===0){a/=p;f.set(p,(f.get(p)||0)+m);}if(a>1)f.set(a,(f.get(a)||0)+m);}
 factor(4,1);factor(A,1);factor(A-B,1);factor(D,2);
 const AA=BigInt(A),BB=BigInt(B),DD=BigInt(D),C=4n*AA*(AA-BB)*DD*DD,limit=root(C),list=[1n];
 for(const [p,a]of f){const before=list.length;let z=1n;for(let j=1;j<=a;j++){z*=BigInt(p);for(let i=0;i<before;i++){const d=z*list[i];if(d<=limit)list.push(d);}}}
 const vals=[];for(const u of list){const v=C/u,z=u+v-2n*DD*(2n*AA-BB);if(z<=0n||z%(2n*BB*BB))continue;
 const k2=z/(2n*BB*BB),k=root(k2);if(k*k!==k2||(v-u)%(-2n*BB))continue;const t=(v-u)/(-2n*BB);
 if(t*t!==(BB*k2-DD)**2n+4n*AA*DD*k2||k>BigInt(Number.MAX_SAFE_INTEGER))throw Error('index certificate');vals.push([Number(k),String(t)]);}
 vals.sort((a,b)=>a[0]-b[0]);return {A,B,D,kt:vals,divisorPairs:list.length};
}function huffCanonical(row){
 const {A,B,D}=row;const es=[0,-A*D,-B*D].sort((a,b)=>a-b),minimum=es[0],p=es[1]-minimum,q=es[2]-minimum,g=Number(gcd(BigInt(p),BigInt(q)));let div=1,rem=g;for(let p=2;p*p<=rem;p++)while(rem%(p*p)===0){rem/=p*p;div*=p;}
 const roots=[0,p/(div*div),q/(div*div)].map(String);const dd=BigInt(D),B0=BigInt(B),modelX=(P)=>divRat(sub(P,R(BigInt(minimum))),R(BigInt(div*div)));
 function divRat(a,b){return R(a[0]*b[1],a[1]*b[0]);}
 const points=[],certificate=[];
 for(const [ki,t0]of row.kt){let k=BigInt(ki),t=BigInt(t0),k2=k*k;
 const X=R(dd*(dd-B0*k2+t),2n*k2),Y=divRat(mul(R(k),mul(X,add(X,R(B0*dd)))),R(dd));
 const z=modelX(X),y=divRat(Y,R(BigInt(div)**3n));
 if(cmp(sq(y),roots.map(e=>sub(z,R(BigInt(e)))).reduce(mul,R(1n))))throw Error('Huff point');
 points.push([z,y]);certificate.push([ki,t0,z.join('/'),y.join('/')]);
 }
 return {roots,points,certificate};}
function huffOriginCharts(row){
 if(row.A<=0||row.B>=0)throw Error('mixed signs');
 const {roots,points}=huffCanonical(row),es=roots.map(BigInt),charts=[];
 for(let i=0;i<row.kt.length;i++){
  const [o,d]=points[i][0],gaps=es.map(e=>o-d*e);if(gaps.some(g=>g<=0n))throw Error('right branch');
  const slope=gaps.reduce(lcm,1n),abc=gaps.map(g=>slope/g),marks=[];
  for(let j=0;j<i;j++){
   const [v,w]=points[j][0],diff=v*d-o*w,den=w*slope;
   if(diff<=0n)throw Error('monotone right branch');
   if(diff%den)continue;
   const x=diff/den,P=abc.reduce((t,z)=>t*(1n+z*x),1n),y=root(P);if(y*y!==P)throw Error('square normalization');
   marks.push([String(x),String(y),row.kt[j][0]]);
  }if(marks.length>=2)charts.push({parameter:[row.A,row.B,row.D],originIndex:row.kt[i][0],abc:abc.map(String),marks:marks.reverse()});
 }return charts;}
const saved=JSON.parse(readFileSync(new URL('./all-positive-huff.json',import.meta.url),'utf8'));
const local={models:0,visits:0,maxD:0,hist:{}};
const section=()=>({ct:0,div:0,max:0,hist:{},best:[],marks:[]}),two=section(),three=section();
for(let a=1;a<=32;a++){const r=invertHuffIndices(32,32,96,a,a);
 local.models+=r.models;local.visits+=r.visits;local.maxD=Math.max(local.maxD,r.maxD);
 for(const[k,v] of Object.entries(r.hist))local.hist[k]=(local.hist[k]||0)+v;
 for(const s of r.multi){const output=s.kt.length===2?two:three;
 const h=allMixedHuffIndices(s.A,s.B,s.D),ks=h.kt.filter(([k])=>k<=96);
 if(ks.length!==s.kt.length||!ks.every(([k,t],i)=>s.kt[i][0]===k&&String(s.kt[i][1])===t))throw Error('inverse/direct mismatch');
 output.ct++;output.div+=h.divisorPairs;output.max=Math.max(output.max,h.kt.length);output.hist[h.kt.length]=(output.hist[h.kt.length]||0)+1;
 if(h.kt.length>=18)output.best.push({A:s.A,B:s.B,D:s.D,kt:h.kt.map(z=>z[0])});
 if(h.kt.length>=3)output.marks.push(...huffOriginCharts(h));
 }}
function normalize(o){const row=v=>JSON.stringify(v);o.best.sort((a,b)=>row(a).localeCompare(row(b)));o.marks.sort((a,b)=>row(a).localeCompare(row(b)));return {ct:o.ct,div:o.div,max:o.max,hist:o.hist,best:o.best,marks:o.marks};}
const format=o=>JSON.stringify({local:o.local,two:normalize(o.two),three:normalize(o.three)});
if(format({local,two,three})!==format(saved))throw Error('all-height Huff census differs');
console.log(JSON.stringify({parameters:local.models,atLeastTwo:two.ct+three.ct,allDivisorPairs:two.div+three.div,max:Math.max(two.max,three.max),charts:[...new Set([...two.marks,...three.marks].map(s=>s.abc.join(',')))].sort()}));
