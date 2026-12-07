'use strict';
// Root a connected shape at an outer occupied s-edge of the hexagon tree.
// The exterior t-neighbors are unselected. Empty separator edges may only
// transmit a distance-two connection through a selected neighbor on each side.
function sparseShapes(K,slack=0){
 const states=Array.from({length:16},(_,s)=>[s>>3,s>>2&1,s>>1&1,s&1]),id=(a,b,x,y)=>8*a+4*b+2*x+y;
 const opts=states.map(([a,b,x,y])=>states.map(([c,d,e,f],mask)=>({l:id(c,d,b,e),r:id(e,f,d,a),cost:Number(!!(a||b||x||f))+Number(!!(a||b||y||c)),seat:a+b,mask,bridge:a||b||x&&f||y&&c,legal:!(a&&b&&((x&&f)||(y&&c)))}))).map(cs=>cs.filter(q=>q.legal));
 let lb=states.map(([a,b,x,y])=>Array.from({length:K+1},(_,i)=>!a&&!b&&!i?x+y:999));
 for(let it=0;it<3*K+4;it++){let v=opts.map(cs=>{let out=Array(K+1).fill(999);for(let q of cs)for(let i=0;i<=K-q.seat;i++)for(let j=0;j<=K-i-q.seat;j++)out[i+j+q.seat]=Math.min(out[i+j+q.seat],q.cost+lb[q.l][i]+lb[q.r][j]);return out;});if(v.every((row,s)=>row.every((x,i)=>x===lb[s][i])))break;lb=v;}
 const memo=new Map();
 function options(s,k,c){
  const out=[], [a,b,x,y]=states[s];if(!k||c<lb[s][k])return out;
  for(let q of opts[s])if(q.bridge)for(let i=0;i<=k-q.seat;i++){let j=k-i-q.seat;for(let t=lb[q.l][i];t+lb[q.r][j]<=c-q.cost;t++){
    let u=c-q.cost-t;if(count(q.l,i,t)&&count(q.r,j,u))out.push([q,q.l,i,t,q.r,j,u]);
  }}return out;
 }
 function count(s,k,c){if(c<lb[s][k])return 0;if(!k)return c===lb[s][0]?1:0;let key=[s,k,c].join();if(memo.has(key))return memo.get(key);let sum=0;for(let[q,l,i,t,r,j,u]of options(s,k,c))sum+=count(l,i,t)*count(r,j,u);memo.set(key,sum);return sum;}
 function roots(k){let out=[];for(let s of [4,8,12]){let [a,b]=states[s];for(let c=lb[s][k];c+a+b<2*k+slack;c++){let n=count(s,k,c);if(n)out.push([s,k,c,n]);}}return out;}
 return {count,options,roots,states};
}
// Reconstruct the actual integral matrices, require three predecessors, then
// examine first-column maps induced by the modular conjugates of S and T.
function enumerateCandidates(K,collect=false,mode={}){
 const Q=sparseShapes(K,mode.slack||0),canonical=a=>{let s=a.find(x=>x!==0);return s<0?a.map(x=>-x):a;},I=[1,0,0,1],S=[0,-1,1,0],T=[1,1,0,1],V=[1,-1,0,1];
 const mul=(a,b)=>canonical([a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]);
 const inv=a=>canonical([a[3],-a[1],-a[2],a[0]]),letters=[S,T,V],key=a=>a.join(),delta=a=>canonical([a[0],-a[1],-a[2],a[3]]);
 function neigh(A){let map=new Map;for(let x of A){map.set(key(x),x);for(let t of letters){let y=mul(x,t);map.set(key(y),y);}}return [...map.values()];}
 const branchCache=new Map;
 // Cache small branches. Stream large ones so independent rooted shapes need not coexist in memory.
 function* cases(s,k,c,sign){
  if(!k){yield [];return;}
  const cacheKey=[s,k,c,sign].join();
  if(k<=9&&branchCache.has(cacheKey)){yield* branchCache.get(cacheKey);return;}
  const [a,b]=Q.states[s],t=sign===1?T:V,child0=mul(S,t),child1=mul(mul(child0,S),t),saved=[];
  for(const [,l,i,z,r,j,w] of Q.options(s,k,c)){
   for(const A of cases(l,i,z,-sign))for(const B of cases(r,j,w,-sign)){
    const row=[];
    if(a)row.push(I);if(b)row.push(canonical(S));
    for(const x of A)row.push(mul(child0,x));for(const y of B)row.push(mul(child1,y));
    if(k<=9)saved.push(row);
    yield row;
   }
  }
  if(k<=9)branchCache.set(cacheKey,saved);
 }
 // The sum over y of ||x^-1 y||_F^2 distinguishes a short list of intrinsic anchors.
 // Conjugation by diag(1,-1) is orthogonal. All comparisons here are exact integers.
 const symbols=new Map();
 function encoded(a){const k=key(a);if(!symbols.has(k))symbols.set(k,symbols.size+1);const n=symbols.get(k);return String.fromCharCode(n>>>16,n&65535);}
 function chartkey(A){
  let B11=0,B12=0,B22=0;
  for(const [a,b,c,d] of A){B11+=a*a+b*b;B12+=a*c+b*d;B22+=c*c+d*d;}
  const scores=A.map(([a,b,c,d])=>{
   const h=(d*d+c*c)*B11,j=2*(d*b+c*a)*B12,k=(b*b+a*a)*B22;
   if(!Number.isSafeInteger(Math.abs(h)+Math.abs(j)+Math.abs(k)))throw Error('anchor precision');
   return h-j+k;
  }),best=Math.min(...scores);
  let v=null;
  for(let i=0;i<A.length;i++)if(scores[i]===best){
   const h=inv(A[i]),arr=A.map(y=>mul(h,y));
   for(const D of [false,true]){
    const code=arr.map(y=>encoded(D?delta(y):y)).sort().join('');
    if(v===null||code<v)v=code;
   }
  }
  return v;
 }
 const localB=[I];let prev=[I],had=new Set([key(I)]);for(let i=1;i<=3;i++){let nx=[];for(let x of prev)for(let t of letters){let y=mul(x,t);if(!had.has(key(y))){had.add(key(y));nx.push(y);}}localB.push(...nx);prev=nx;}
 const far=prev,near=localB.slice(0,localB.length-far.length);
 let ma=0,mtr=0,mc=0,mp=0,both=0,comparisons=0;const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);const seen=new Set,bad=[],owned=[];let count=0,included=0,exp=0,valid=0,least=2*K;
 const roots=Q.roots(K).filter(([s,,c])=>{
   const size=c+Q.states[s][0]+Q.states[s][1];
   return (mode.closedMin===undefined||size>=mode.closedMin) && (mode.closedMax===undefined||size<=mode.closedMax) && (mode.rootState===undefined||s===mode.rootState);
 });
 for(let [s,kk,c,n]of roots)for(let X of cases(s,kk,c,1)){
 count++;
 if(mode.shards){let a=0,b=0,c=0;for(const [i,j,k,l] of X){a=(a+i*i+j*j)%1009;b=(b+i*k+j*l)%1009;c=(c+k*k+l*l)%1009;}
  const bucket=(((a*c-b*b)%1009)+1009)%1009%mode.shards;if(bucket!==mode.shard)continue;}
 included++;let ck=chartkey(X);if(seen.has(ck))continue;seen.add(ck);let A=X,invA=A.map(inv),N=neigh(A),Nk=new Set(N.map(key));if(A.length!==K||N.length!==c+Q.states[s][0]+Q.states[s][1])throw Error('unexpected geometry');let A2=new Set(A.flatMap(x=>near.map(h=>key(mul(x,h)))));if(!A.every(x=>far.some(z=>!A2.has(key(mul(x,z))))))continue;exp++;if(mode.shapesOnly){owned.push(A);continue;}for(let a of N)ma=Math.max(ma,...a.map(Math.abs));
 let U=new Map,W=new Map;for(let b of N)for(let ai of invA){let x=mul(b,ai),tr=x[0]+x[3];mtr=Math.max(mtr,Math.abs(tr));if(!tr)U.set(key(x),x);else if(Math.abs(tr)===2&&key(x)!==key(I))W.set(key(x),x);}
 function extra(hs){let ext=new Set;for(let x of A)for(let h of hs){let a=mul(h,x);const height=Math.max(...a.map(Math.abs));mc=Math.max(mc,height);
 if(height+ma>=1025)for(const b of N)for(const sg of [-1,1]){
  let g=0;for(let i=0;i<4;i++){g=gcd(g,Math.abs(a[i]-sg*b[i]));if(g>0&&g<1025)break;}
  if(g>=1025)throw Error('possible additional congruence divisor '+g);
  comparisons++;
 }
 let k=key(a);if(!Nk.has(k)){ext.add(k);if(ext.size+N.length>=2*K)return null}}return ext;}
 let us=[...U.values()].map(u=>[u,extra([u])]).filter(([,a])=>a),vs=[...W.values()].map(v=>[v,extra([v])]).filter(([,a])=>a);
 both+=us.length*vs.length;for(let [u,e]of us)for(let [v,d]of vs){let uv=mul(u,v);mp=Math.max(mp,Math.abs(uv[0]+uv[3]));if(Math.abs(uv[0]+uv[3])!==1)continue;let sz=new Set([...e,...d]).size+N.length;if(sz<2*K){valid++;least=Math.min(least,sz);if(collect)bad.push({A,u,v,sz});}}
 }
 return {owned,included,comparisons,both,ma,mtr,mc,mp,K,count,unique:seen.size,exposed:exp,valid,least,bad};
}
function shearLength(A,cap=100000){
 const [a,b,c,d]=A,opts=[A,[b,-a,d,-c],[-c,-d,a,b],[-d,c,b,-a]];
 for(let v of opts){let sign=v.every(x=>x>=0)?1:v.every(x=>x<=0)?-1:0;if(!sign)continue;
  let [w,x,y,z]=v.map(t=>sign*t),count=0;
  while(w!==1||x||y||z!==1){let n;if(w>=y&&x>=z){n=Math.min(y?Math.floor(w/y):Infinity,z?Math.floor(x/z):Infinity);w-=n*y;x-=n*z;}
   else if(y>=w&&z>=x){n=Math.min(w?Math.floor(y/w):Infinity,x?Math.floor(z/x):Infinity);y-=n*w;z-=n*x;}else throw Error('incomparable positive rows');
   if(!n)throw Error('zero quotient');count+=n;if(count>=cap)return count;
  }return count;
 }throw Error('positive chart missing');
}
function cuspCheck(){
 // 19088 is a strict upper bound for the operator norm at marked length 32.
 const H=19088;let candidates=0,minimum=Infinity;
 for(let n=1025;n<=H;n++)for(let z=1;n*z<=H;z++){
  for(let x=Math.ceil((-H-1)/n);1+n*x<=H;x++)for(let y=Math.ceil((-H-1)/n);1+n*y<=H;y++){
   const numerator=x+y+n*x*y;if(numerator%z)continue;
   const b=numerator/z;if(Math.abs(b)>H)continue;
   const t=(b%n+n)%n;if(Math.min(t,n-t)<=32)continue;
   const len=shearLength([1+n*x,b,n*z,1+n*y]);candidates++;minimum=Math.min(minimum,len);
  }
 }
 if(candidates!==718912||minimum!==70)throw Error('cusp matrix certificate');
 return {candidates,minimum};
}
function main(){
 const {solveModel}=require('./exposed-terminal-profile.cjs');
 const table=solveModel(3,16,4).profile;
 const split=(k,left,max,extra)=>{if(!left){if(extra<2*k)throw Error('disjoint components');return;}
  for(let j=1;j<=Math.min(left,max);j++)split(k,left-j,j,extra+table[j][0]/2);};
 const geometry=[];
 for(let k=13;k<=16;k++){
  split(k,k,k-1,0);
  const x=enumerateCandidates(k);
  if(x.both!==0||x.ma+x.mc>=1025||x.mtr+2>=1025||!x.exposed)throw Error('two-sided fold');
  delete x.bad;geometry.push(x);
 }
 const fs=require('node:fs'),path=require('node:path');
 const archive=path.resolve(__dirname,'../../enumeration/signed-sphere-polynomials-2-1024.csv');
 const rows=fs.readFileSync(archive,'utf8').trim().split('\n').slice(1).map(l=>l.split(',').map(Number));
 if(rows.length!==1023||rows.some((v,i)=>v[0]!==i+2))throw Error('incomplete historical census');
 const small=rows.filter(v=>v[0]>=4&&v.at(-1)<=32);
 if(small.length!==904||small.some(v=>v.at(-1)>v.at(-2)))throw Error('original signed finite levels');
 console.log(JSON.stringify({geometry,cusp:cuspCheck(),smallLevels:small.length}));
}
if(require.main===module)main();
module.exports={sparseShapes,enumerateCandidates,shearLength,cuspCheck};
