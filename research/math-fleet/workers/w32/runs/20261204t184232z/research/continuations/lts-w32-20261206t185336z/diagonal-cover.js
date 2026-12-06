// Research only: exact CRT compact translated rectangular masks.
// Node >=18: node experiment.js > receipt.json
function assert(x,msg){if(!x)throw Error(msg)}
const mod=(a,p)=>(a%p+p)%p;
function prime(p){if(p<2)return false;for(let i=2;i*i<=p;i++)if(p%i===0)return false;return true}
function primesAfter(x,m){const a=[];for(let p=x+1;a.length<m;p++)if(p%4===1&&prime(p))a.push(p);return a}
function root(p){for(let i=1;i<p;i++)if(i*i%p===p-1)return i;throw Error('no root')}
function inv(a,p){let t=0n,u=1n,b=p;while(a){const q=b/a;[b,a]=[a,b%a];[t,u]=[u,t-q*u]}assert(b===1n,'inverse');return mod(t,p)}
const fac=n=>{let f=1n;for(let i=2;i<=n;i++)f*=BigInt(i);return f};
const choose=(n,j)=>fac(n)/fac(j)/fac(n-j);
function ie(d,ps){let z=0n;for(let j=0;j<=d;j++){let v=choose(d,j);for(const p of ps)v*=BigInt(p-j)**2n;z+=j%2?-v:v}return z}
function expected(d,ps){let m=ps.length;if(2*m<d)return 0n;if(2*m===d)return fac(d);if(2*m===d+1)return fac(d)*BigInt(ps.reduce((a,p)=>a+2*p,0)-2*m*m+m);return null}
function localDP(D,ps){let d=D.length,M=1<<d,a=Array(M).fill(0n);a[0]=1n;let checks=0;
for(const p of ps){let c=Array(M).fill(0n);for(let x=0;x<p;x++)for(let y=0;y<p;y++){let hit=0;for(let i=0;i<d;i++){const [u,v]=D[i];if(((x+u)**2+(y+v)**2)%p===0)hit|=1<<i;checks++}c[hit]++}let b=Array(M).fill(0n);for(let i=0;i<M;i++)if(a[i])for(let j=0;j<M;j++)if(c[j])b[i|j]+=a[i]*c[j];a=b}
return {count:a[M-1],checks}}
let seed=6612026;function rnd(){seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed/4294967296}
function shuffle(a){a=a.slice();for(let i=a.length-1;i;i--){const j=Math.floor(rnd()*(i+1));[a[i],a[j]]=[a[j],a[i]]}return a}
function gcd(a,b){while(b)[a,b]=[b,a%b];return a<0n?-a:a}
const sq=(x,y)=>x*x+y*y;
function crtContext(ps){const P=ps.reduce((z,p)=>z*BigInt(p),1n);return {P,coeff:ps.map(p=>{let q=BigInt(p),m=P/q;return m*inv(m%q,q)})}}
function center(x,P,parity){let y=mod(x,P);if(Number(y%2n)!==parity)y+=P;return y>P?y-2n*P:y}
function ratio(x,p){return Number((x<0n?-x:x)*1000000000n/p)/1e9}
function masks(s){const A=[],B=[],D=[];for(let i=0;i<s;i++)for(let j=0;j<s+1;j++)A.push([2*i+1,2*j-1]);for(let i=0;i<s+1;i++)for(let j=0;j<s;j++)B.push([2*i,2*j]);for(let x=-(2*s-1);x<=2*s-1;x+=2)for(let y=-(2*s-1);y<=2*s-1;y+=2)D.push([x,y]);return {A,B,D}}
function matching(D,axis){if(axis){let lookup=new Map(D.map((v,i)=>[v.join(','),i]));return shuffle(D.map((v,i)=>[v,i]).filter(([v])=>v[1]>0).map(([v,i])=>[i,lookup.get([v[0],-v[1]].join(','))]))}
let a=shuffle(D.map((_,i)=>i)),r=[];for(let i=0;i<a.length;i+=2)r.push([a[i],a[i+1]]);return r}
function residuePair(D,e,p,r){let [i,j]=e;if(rnd()<.5)[i,j]=[j,i];let [u,v]=D[i],[w,z]=D[j];let P=BigInt(p),R=BigInt(r);let a=mod(-BigInt(u)-R*BigInt(v),P),b=mod(-BigInt(w)+R*BigInt(z),P);return [mod((a+b)*inv(2n,P),P),mod((a-b)*inv(mod(2n*R,P),P),P)]}
function trial(D,blocks,ctx,axis){let X=0n,Y=0n,all=[],off=0;for(const block of blocks){let M=matching(D,axis);all.push(M.map(([i,j])=>i<j?i+','+j:j+','+i).sort());for(let h=0;h<block.length;h++){let p=block[h],r=root(p),[x,y]=residuePair(D,M[h],p,r);if(axis)assert(y===0n,'axis');X+=ctx.coeff[off]*x;Y+=ctx.coeff[off]*y;off++}}
X=center(X,ctx.P,1);Y=center(Y,ctx.P,0);
let common=all[0].filter(e=>all.every(M=>M.includes(e))).length;
let vals=D.map(([x,y])=>sq(X+BigInt(x),Y+BigInt(y))),K=new Set(vals).size,g=vals.reduce(gcd,0n);
assert(g===1n,'primitive');assert(K>=D.length-common,'matching lower');if(axis)assert(K===D.length/2,'reflection exact');
let height=sq(X,Y);return {X,Y,K,common,height}}
function audit(s,blocks,w){const {A,B,D}=masks(s),X=w.X,Y=w.Y;let H=new Map(),V=new Map(),sig=new Map(),checks=0;const actualA=A.map(([x,y])=>[X+BigInt(x),Y+BigInt(y)]),actualB=B.map(([x,y])=>[BigInt(x),BigInt(y)]);
for(const [x,y] of actualA)for(const [u,v] of actualB){let dx=x-u,dy=y-v;let z=sq(dx,dy);assert(z>0n,'disjoint');H.set(z,(H.get(z)||0)+1);let key=dx+','+dy;V.set(key,z);for(const block of blocks){assert(block.some(p=>z%BigInt(p)===0n),'complete coverage');checks++}}
assert(V.size===D.length,'difference count');assert(H.size===w.K,'palette');let g=[...H.keys()].reduce(gcd,0n);assert(g===1n,'gcd');
for(const [v,z] of V){let fingerprint=blocks.map(block=>block.filter(p=>z%BigInt(p)===0n).join(',')).join('|');assert(fingerprint.split('|').every(q=>q&&!q.includes(',')),'exact tight hit');let ar=sig.get(fingerprint)||[];ar.push(v);sig.set(fingerprint,ar)}
let dup=[...sig.values()].filter(a=>a.length===2).length;assert([...sig.values()].every(a=>a.length<=2)&&dup===w.common,'support classes');
return {pairs:A.length*B.length,checks,uniqueVectors:V.size,palette:H.size,primitive:g===1n,supportDoubletons:dup,histogram:[...H].sort((a,b)=>a[0]<b[0]?-1:1).map(([z,c])=>[z.toString(),c]),A:actualA.map(v=>v.map(String)),B:actualB.map(v=>v.map(String))}}

function diagonalRun(){let cases=[];for(let s of [2,3,4,6,8,12,16]){let {A,B,D}=masks(s);let ds=Array.from({length:2*s-1},(_,i)=>2*(i-s+1)),m=ds.length,blocks=[],x=4*s-2;
for(let k=0;k<3;k++){let block=primesAfter(x,m);blocks.push(block);x=8*block.at(-1)}
for(let k of [2,3]){let bs=blocks.slice(0,k),ps=bs.flat(),ctx=crtContext(ps),rs=ps.map(root);
let bestM=null,signs=null;for(let i=0;i<512;i++){let rr=rs.map((v,j)=>rnd()<.5?v:ps[j]-v),M=center(rr.reduce((a,v,j)=>a+ctx.coeff[j]*BigInt(v),0n),ctx.P,0);if(M<0n){M=-M;rr=rr.map((v,j)=>ps[j]-v)}if(M<=BigInt(4*s*s))continue;if(bestM===null||M<bestM){bestM=M;signs=rr}}
assert(bestM!==null,'M not found');let bestU=null,bestR=null,chosen=null;
for(let i=0;i<512;i++){let cc=bs.flatMap(()=>shuffle(ds)),U=center(cc.reduce((a,c,j)=>a-ctx.coeff[j]*BigInt(signs[j])*BigInt(c),0n),ctx.P,0);
let R=[...A.map(([x,y])=>bestM*BigInt(x)+U),...B.map(([x,y])=>bestM*BigInt(x))].reduce((a,v)=>{let t=v<0n?-v:v;return t>a?t:a},0n);if(bestR===null||R<bestR){bestR=R;bestU=U;chosen=cc}}
let AA=A.map(([x,y])=>[bestM*BigInt(x)+bestU,BigInt(y)]),BB=B.map(([x,y])=>[bestM*BigInt(x),BigInt(y)]);
let H=new Map(),g=0n,allHitCounts=new Map(),pairCount=0;for(let [x,y] of AA)for(let [u,v] of BB){let z=sq(x-u,y-v);assert(z>0n,'disjoint');g=gcd(g,z);H.set(z,(H.get(z)||0)+1);pairCount++;let counts=bs.map(b=>b.filter(p=>z%BigInt(p)===0n).length);assert(counts.every(c=>c>=1),'coverage');let key=counts.join(',');allHitCounts.set(key,(allHitCounts.get(key)||0)+1)}
assert(g===1n&&H.size===2*s*s,'exact scalar palette');
let hitSets=ps.map((p,j)=>D.filter(([x,y])=>sq(bestM*BigInt(x)+bestU,BigInt(y))%BigInt(p)===0n).length);
cases.push({s,n:A.length,k,blocks:bs,period:String(ctx.P),periodDigits:String(ctx.P).length,M:String(bestM),U:String(bestU),assignedDiagonal:chosen,primeMass:ps.reduce((z,p)=>z+Math.log(p)/p,0),primesPerBlock:m,selectedHeightRatio:ratio(bestR,ctx.P),selectedWidth:String(bestR),palette:H.size,primitive:true,pairCount,minPrimeHits:Math.min(...hitSets),maxPrimeHits:Math.max(...hitSets),hitCountHistogram:[...allHitCounts],A:AA.map(v=>v.map(String)),B:BB.map(v=>v.map(String)),histogram:[...H].map(([z,c])=>[String(z),c]).sort((a,b)=>BigInt(a[0])<BigInt(b[0])?-1:1)})}}
return cases}

console.log(JSON.stringify(diagonalRun(),null,2));
