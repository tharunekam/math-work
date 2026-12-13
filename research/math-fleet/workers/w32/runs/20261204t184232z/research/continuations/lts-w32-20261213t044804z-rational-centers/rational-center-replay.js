function research(){
const assert=(x,msg)=>{if(!x)throw Error(msg||"assertion")},abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a},N=([x,y])=>x*x+y*y,mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],sub=([x,y],[u,v])=>[x-u,y-v],conj=([x,y])=>[x,-y],dot=([x,y],[u,v])=>x*u+y*v,det=([x,y],[u,v])=>x*v-y*u,pow=(p,k)=>p**BigInt(k);
const pools=[[[2,1],[3,2],[6,1]],[[2,1],[10,1],[14,1]],[[2,1],[3,2],[4,1],[5,2],[6,1]],[[2,1],[3,2],[10,1],[14,1],[20,1]],[[2,1],[3,2],[4,1],[5,2],[6,1],[10,1],[14,1]]];
const choose=(arr,k)=>{if(k===0)return [[]];if(arr.length<k)return [];return arr.flatMap((a,i)=>choose(arr.slice(i+1),k-1).map(s=>[a,...s]))};
function groups(pool,d){const I=pool.map((_,i)=>i), out=[];for(const c of choose(I,d))for(const e of choose(I.filter(i=>!c.includes(i)),d)){const S=I.filter(i=>!c.includes(i)&&!e.includes(i)), arr=[];for(let bits=0;bits<2**S.length;bits++){let tag=I.map(i=>c.includes(i)?[1,1]:[0,0]),v=0;for(let i=0;i<S.length;i++){let b=(bits>>(S.length-1-i))&1;tag[S[i]]=[1-b,b];v+=b}let gamma=[1n,0n];for(let i=0;i<I.length;i++)for(let j=0;j<2;j++)if(tag[i][j])gamma=mul(gamma,j?conj(pool[i]):pool[i]);arr.push({tag,gamma,par:v%2})}out.push({rad:I.map(i=>c.includes(i)?2:e.includes(i)?0:1),arr})}return out.sort((a,b)=>a.rad.join("").localeCompare(b.rad.join("")))}
const axis=s=>[[s,0n],[0n,s],[-s,0n],[0n,-s]],diag=s=>[[s,s],[-s,s],[-s,-s],[s,-s]];
function run(idx,d,h,control,mode){const pool=pools[idx].map(a=>a.map(BigInt)),ps=pool.map(N),P=ps.reduce((a,b)=>a*b,1n), A=[],B=[];let gi=0;
for(const {arr} of groups(pool,d)){let U=mode===0?Array.from({length:h},(_,i)=>[BigInt(i+1),0n]):mode===1?(gi%3===0?axis(1n):gi%3===1?diag(1n):[...axis(2n),...diag(2n)]):[...axis(1n),...diag(1n),...axis(3n)];gi++;
for(let i=0;i<arr.length;i++){const a=arr[i], color=control?Number(i>=arr.length/2):a.par;for(const u of U){assert(gcd(N(u),P)===1n);(color?B:A).push({...a,u,z:mul(a.gamma,u),key:JSON.stringify(a.tag)})}}}
assert(A.length===B.length&&new Set([...A,...B].map(a=>a.z.join(","))).size===2*A.length,"cardinality/disjointness");
let pal=new Set(),G=0n,maxlabel=0n,maxradius2=0n,strict=0,certs=0,secants=0,triples=0,oneSided=0,denChecks=0,maxSame=0,bycolor=[],pairEdges=0;
for(const a of [...A,...B])if(N(a.z)>maxradius2)maxradius2=N(a.z);
for(const [C,D] of [[A,B],[B,A]]){let maxfiber=0,pairs=0,crossrad=0;for(const a of C){const F=new Map();for(const b of D){let L=N(sub(a.z,b.z));if(C===A){pairEdges++;pal.add(L);G=gcd(G,L);if(L>maxlabel)maxlabel=L;for(let j=0;j<ps.length;j++){const [x,y]=a.tag[j],[u,v]=b.tag[j],l=Math.min(x,u)+Math.min(y,v),p=ps[j];assert(L%pow(p,l)===0n,"minimum valuation");certs++;if(x!==u&&y!==v){assert(L%pow(p,l+1)!==0n,"strict valuation");strict++}}}
if(!F.has(L))F.set(L,[]);F.get(L).push(b)}
for(const f of F.values()){maxfiber=Math.max(maxfiber,f.length);const byTag=new Map();for(let i=0;i<f.length;i++){let b=f[i];if(!byTag.has(b.key))byTag.set(b.key,[]);byTag.get(b.key).push(b);for(let j=0;j<i;j++){pairs++;if(N(b.z)!==N(f[j].z))crossrad++}}
for(const v of byTag.values()){maxSame=Math.max(maxSame,v.length);if(v.length<2)continue;const gamma=v[0].gamma,k=N(gamma),[cx,cy]=mul(a.z,conj(gamma)),g=gcd(k,gcd(cx,cy)),q=k/g,hx=cx/g,hy=cy/g;let qp=1n,J=[1n,0n];for(let j=0;j<ps.length;j++){const [x,y]=a.tag[j],[u,w]=v[0].tag[j],e=Math.max(0,u-x),f=Math.max(0,w-y);qp*=pow(ps[j],Math.max(e,f));for(let t=0;t<Math.abs(e-f);t++)J=mul(J,e>f?conj(pool[j]):pool[j])}assert(q===qp,"denominator formula");denChecks++;const normJ=N(J);for(let i=0;i<v.length;i++)for(let j=0;j<i;j++){const delta=sub(v[i].u,v[j].u);assert(q*(N(v[i].u)-N(v[j].u))===2n*(hx*delta[0]+hy*delta[1]),"circle identity");const z=mul(delta,conj(J));assert(z.every(x=>x%normJ===0n),"one-sided Gaussian lattice");secants++;if(normJ>1n)oneSided++;for(let t=0;t<j;t++){const D=det(sub(v[j].u,v[t].u),sub(v[i].u,v[t].u));assert(D!==0n&&2n*D%q===0n,"triangle denominator");triples++}}}
}}bycolor.push({maxfiber,pairs,crossrad,nonreflection:crossrad})}
assert(maxradius2<P*P,"subperiod");let roll=0n;for(const x of [...pal].sort((a,b)=>a<b?-1:a>b?1:0))roll=(roll*1099511628211n+x)&((1n<<64n)-1n);
return {pool:idx,primes:ps.map(Number),defects:d,multipliers:h,control,mode,n:A.length,K:pal.size,gcd:G.toString(),maxradius2:maxradius2.toString(),maxlabel:maxlabel.toString(),period:P.toString(),strict_checks:strict,divisibility_checks:certs,bycolor,pairEdges,secants,triples,oneSided,denChecks,maxSame,roll:roll.toString()}
}
const rows=[];for(const [i,d,h] of [[0,0,1],[0,1,1],[1,0,3],[1,1,3],[2,0,1],[2,1,1],[2,2,1],[3,1,1],[4,1,1]])for(const c of [false,true])rows.push(run(i,d,h,c,0));
for(const [i,d,m] of [[0,0,1],[0,1,2],[1,0,2],[1,1,1],[2,1,1],[2,2,1],[3,1,1],[3,1,2]])for(const c of [false,true])rows.push(run(i,d,0,c,m));
return rows;
}
console.log(JSON.stringify(research(),null,2));
