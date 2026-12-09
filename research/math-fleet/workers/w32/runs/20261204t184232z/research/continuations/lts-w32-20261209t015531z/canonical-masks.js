function experiment(){
const P=[[5n,2n,1n],[13n,3n,2n],[17n,4n,1n],[101n,10n,1n],[109n,10n,3n],[113n,8n,7n]],q=P.reduce((a,p)=>a*p[0],1n);
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],conj=a=>[a[0],-a[1]],sub=(a,b)=>[a[0]-b[0],a[1]-b[1]],N=a=>a[0]*a[0]+a[1]*a[1],abs=x=>x<0n?-x:x,mod=(x,m)=>(x%m+m)%m,key=a=>a.join(","),gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return abs(a)},cmp=(a,b)=>a<b?-1:a>b?1:0;
const slots=[0,1,2,3,4,5],fac=(i,w)=>[P[i][1],((w>>i)&1)?-P[i][2]:P[i][2]],gamma=(w,S=slots)=>S.reduce((a,i)=>mul(a,fac(i,w)),[1n,0n]),quot=(a,g)=>{let x=mul(a,conj(g)),d=N(g);if(x.some(t=>t%d))throw Error("division");return x.map(t=>t/d)},residue=(a,g)=>key(mul(a,conj(g)).map(t=>mod(t,N(g))));
const words=[];for(let w=0;w<64;w++){let a=0,b=0;for(let i=0;i<6;i++)if(i<3)a^=(w>>i)&1;else b^=(w>>i)&1;if(!a&&!b)words.push(w)}
function full(w,mode,color){if(mode==="primitive")return [];let rank=i=>((((w>>i)&1)===color)?0:10)+((i+(w>>3)+color)%3),lo=[0,1,2].sort((i,j)=>rank(i)-rank(j)||i-j),hi=[3,4,5].sort((i,j)=>rank(i)-rank(j)||i-j);return mode==="double"?[lo[0],hi[0]]:[lo[0],lo[1],hi[0]]}
function make(n,mode,color){
let arr=[],seen=new Set(),m=n/4;
function add(w,F,count,anchor){
let h=mul(gamma(w),F.reduce((a,i)=>mul(a,conj(fac(i,w))),[1n,0n])),radius=2,chosen=[];
while(chosen.length<count){let cand=[];for(let x=-radius;x<=radius;x++)for(let y=-radius;y<=radius;y++){if(x*x+y*y>radius*radius||((x+y)%2+2)%2!==color||gcd(BigInt(x*x+y*y),q)!==1n)continue;let z=mul(h,[BigInt(x),BigInt(y)]);if(!seen.has(key(z)))cand.push({z,w,F,anchor,weight:N(z)})}cand.sort((a,b)=>cmp(a.weight,b.weight)||cmp(abs(a.z[1]),abs(b.z[1]))||cmp(a.z[0],b.z[0])||cmp(a.z[1],b.z[1]));chosen=cand.slice(0,count);if(chosen.length<count)radius*=2;if(radius>1024)throw Error("quota")}
for(let c of chosen){if(seen.has(key(c.z)))throw Error("dup");seen.add(key(c.z));arr.push(c)}
}
if(color===0){add(0,[],m,true);for(let j=1;j<16;j++)add(words[j],full(words[j],mode,color),Math.floor((n-m)*j/15)-Math.floor((n-m)*(j-1)/15),false)}else for(let j=0;j<16;j++)add(words[j],full(words[j],mode,color),n/16,false);
if(arr.length!==n)throw Error("size");for(let c of arr){if(N(c.z)%q||mod(c.z[0]+c.z[1],2n)!==BigInt(color))throw Error("norm parity");for(let i of slots)if(c.z.every(x=>x%P[i][0]===0n)!==c.F.includes(i))throw Error("full set");}return arr;
}
function analyze(n,mode){
let A=make(n,mode,0),B=make(n,mode,1),C=A.filter(a=>a.anchor),K=new Set(),gcdK=0n,minPin=n,maxFiber=0,ordered=0,groups=new Map(),labelClass=new Map(),maxN=A.concat(B).reduce((m,c)=>c.weight>m?c.weight:m,0n),T=maxN/q;
for(let b of B){let S=slots.filter(i=>((b.w>>i)&1)&&!b.F.includes(i)),w=S.reduce((s,i)=>s+(1<<i),0),e=S.reduce((s,i)=>s*P[i][0],1n);if(!groups.has(e)){let alpha=gamma(0,S);groups.set(e,{w,g:gamma(0,slots.filter(i=>!S.includes(i))),alpha,beta:conj(alpha),pts:[],labels:new Set(),vectors:new Set(),assigned:new Set()})}let v=groups.get(e);b.e=e;v.pts.push(b);v.assigned.add(b.w);quot(b.z,gamma(w))}
let directReplay=new Set(),replayClasses=new Map(),numberChecks=0;
for(let a of A){let f=new Map();for(let b of B){let d=sub(a.z,b.z),k=N(d);if(!k||!P.slice(0,3).some(p=>k%p[0]===0n)||!P.slice(3).some(p=>k%p[0]===0n))throw Error("mixed pair");K.add(k);gcdK=gcd(gcdK,k);f.set(k,(f.get(k)||0)+1);
if(a.anchor){let v=groups.get(b.e);if(gcd(q,k)!==q/b.e||labelClass.has(k)&&labelClass.get(k)!==b.e)throw Error("decoding");labelClass.set(k,b.e);v.labels.add(k);v.vectors.add(key(quot(d,v.g)))}
// independently use expanded norm and dot product, no assigned word
let k2=a.weight+b.weight-2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);if(k2!==k)throw Error("expanded");directReplay.add(k2);if(a.anchor){let e=q/gcd(q,k2);if(!replayClasses.has(e))replayClasses.set(e,new Set());replayClasses.get(e).add(k2)}
// exact Number check when distance is representable in safe integer range
if(k<=BigInt(Number.MAX_SAFE_INTEGER)){let x=Number(a.z[0])-Number(b.z[0]),y=Number(a.z[1])-Number(b.z[1]);if(!Number.isSafeInteger(x*x+y*y)||BigInt(x*x+y*y)!==k)throw Error("number");numberChecks++}
}minPin=Math.min(minPin,f.size);for(let j of f.values()){maxFiber=Math.max(maxFiber,j);ordered+=j*(j-1)}}
let U=C.map(a=>quot(a.z,gamma(0))),stats=[],merged=0,overlap=0,hi=0,lo=0,weighted=0n;
for(let [e,v] of [...groups].sort((a,b)=>cmp(a[0],b[0]))){let V=v.pts.map(b=>quot(b.z,gamma(v.w))),r=new Set(U.map(u=>residue(u,v.beta))).size,s=new Set(V.map(z=>residue(z,v.alpha))).size,m=U.length,l=V.length,D=v.vectors.size,L=v.labels.size,cell=m*s+l*r-r*s,pin=new Set(v.pts.map(b=>N(sub(C[0].z,b.z)))).size;
if(D<cell||L<s||pin<s||e>4n*T&&pin!==l||e>T&&9*pin<l||e<=T&&9n*T*BigInt(D)<BigInt(m*l)*e)throw Error("bound");
let check=replayClasses.get(e);if(!check||check.size!==L||[...v.labels].some(k=>!check.has(k)))throw Error("class replay");if(v.assigned.size>1)merged++;
let raw=new Map();for(let a of C)for(let b of v.pts){let k=N(sub(a.z,b.z));if(!raw.has(k))raw.set(k,new Set());raw.get(k).add(b.w)}let ov=[...raw.values()].filter(s=>s.size>1).length;overlap+=ov;
if(e>T)hi+=l;else{lo+=l;weighted+=e*BigInt(l*l)}
stats.push({e:String(e),l,r,s,D,L,cell,pin,assigned:v.assigned.size,overlap:ov});
}
if([...groups.values()].reduce((s,v)=>s+v.labels.size,0)!==labelClass.size||directReplay.size!==K.size||[...K].some(k=>!directReplay.has(k)))throw Error("complete replay");
return {n,mode,q:String(q),T:String(T),K:K.size,gcd:String(gcdK),minPin,maxFiber,ordered,anchor:C.length,anchorPalette:labelClass.size,classes:groups.size,merged,overlap,hi,lo,weighted:String(weighted),numberChecks,stats};
}
let results=[];for(let n of [128,256,512])for(let mode of ["primitive","double","triple"])results.push(analyze(n,mode));
return {primes:P.map(p=>p.map(String)),results,pairs:results.reduce((s,r)=>s+r.n*r.n,0),classChecks:results.reduce((s,r)=>s+r.classes,0),actualAssignedOverlap:results.reduce((s,r)=>s+r.overlap,0),numberChecks:results.reduce((s,r)=>s+r.numberChecks,0)};
}
console.log(JSON.stringify(experiment(),null,2));
