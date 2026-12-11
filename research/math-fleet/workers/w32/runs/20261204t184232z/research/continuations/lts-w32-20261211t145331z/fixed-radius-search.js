function search(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],norm=([a,b])=>a*a+b*b,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a},bc=x=>{let n=0;for(;x;x&=x-1)n++;return n},ps=(start,n)=>{let a=[];for(let p=start;a.length<n;p++){if(p%4!==1)continue;let q=2;while(q*q<=p&&p%q!==0)q++;if(q*q>p)a.push(p)}return a},factor=p=>{for(let x=1;x*x<p;x+=2){let y=Math.sqrt(p-x*x);if(Number.isInteger(y)&&y%2===0)return[BigInt(x),BigInt(y)]}throw Error("factor")};
let rng=20261211;function rand(){rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng}
function test(L,groups,trialCount){
const m=3,g=groups.length,b=g*L,rows=groups.flatMap(e=>Array.from({length:L},()=>e)),N=(b+1)*m,P=[...ps(5,Math.floor(N/2)),...ps(1009,N-Math.floor(N/2))],F=P.map(factor),Q=P.reduce((a,p)=>a*BigInt(p),1n),A=[],B=[];
for(let t=0;t<(1<<b);t++){let ev=true,od=true;for(let h=0;h<g;h++){let z=bc((t>>(h*L))&((1<<L)-1))%2;ev&&=z===0;od&&=z===1}for(let a=0;a<4;a++){if(ev)A.push([t,a]);if(od)B.push([t,a])}}
let n=A.length,best=null,baseline=null,all=[],maxr=null;
function points(mask,src){return src.map(([t,a])=>{let z=[1n,0n];for(let k=0;k<N;k++){let i=Math.floor(k/m),j=k%m+1,[x,y]=F[k];if(i<b&&rows[i][(t>>i)&1]===j)z=mul(z,[BigInt(P[k]),0n]);else z=mul(z,[x,((bc(a&j)%2)^Number((mask>>BigInt(k))&1n))?-y:y])}return z})}
function evalMask(mask,deep=false){let X=points(mask,A),Y=points(mask,B),S=new Set(),G=0n,radius=0n,coll=new Map(),support=new Set(),minA=n,minB=n;
for(let z of [...X,...Y]){let v=norm(z);if(v>radius)radius=v}
for(let i=0;i<n;i++){let pin=new Set();for(let j=0;j<n;j++){let z=X[i],w=Y[j],d=norm([z[0]+w[0],z[1]+w[1]])/4n;if(d<=0n)throw Error("zero");if(deep){if(!coll.has(d))coll.set(d,[]);coll.get(d).push([i,j]);support.add(gcd(d,Q))}S.add(d);pin.add(d);G=gcd(G,d)}minA=Math.min(minA,pin.size)}
if(maxr===null)maxr=radius;else if(radius!==maxr)throw Error("radius mismatch");
let result={mask:mask.toString(),K:S.size,gcd:G.toString(),radius2:radius.toString(),minA};
if(deep){let x=X.map(z=>[(z[0]-1n)/2n,z[1]/2n]),y=Y.map(z=>[(-z[0]-1n)/2n,-z[1]/2n]);if(new Set([...x,...y].map(z=>z.join(","))).size!==2*n)throw Error("overlap");let nx=x.map(norm),ny=y.map(norm),T=new Set();for(let j=0;j<n;j++){let pin=new Set();for(let i=0;i<n;i++){let d=nx[i]+ny[j]-2n*(x[i][0]*y[j][0]+x[i][1]*y[j][1]);if(!S.has(d))throw Error("replay");T.add(d);pin.add(d)}minB=Math.min(minB,pin.size)}if(T.size!==S.size)throw Error("replay count");
let extra=[];for(let [d,v] of coll)if(v.length>1){let pairs=new Set(v.map(([i,j])=>A[i][0]+":"+B[j][0]));if(pairs.size<2)throw Error("unexpected within-type-pair collision (all columns covered)");extra.push({d:d.toString(),edges:v.map(([i,j])=>[A[i],B[j]])})}result={...result,minB,supports:support.size,collisionLabels:extra.length,collisionEdges:extra.reduce((s,v)=>s+v.edges.length,0),extra:extra.slice(0,32),replayEdges:n*n}}
return result}
for(let i=0;i<trialCount;i++){let mask=i===0?0n:(BigInt(rand())<<32n|BigInt(rand()))&((1n<<BigInt(N))-1n),v=evalMask(mask);all.push({mask:v.mask,K:v.K,gcd:v.gcd,minA:v.minA});if(!best||v.K<best.K&&v.gcd==="1")best=v;if(i===0)baseline=v}
return {L,groups,n,trialCount,primeList:P,baseline:evalMask(BigInt(baseline.mask),true),best:evalMask(BigInt(best.mask),true),trials:all,completeEdges:trialCount*n*n+2*n*n}
}
return [test(3,[[1,2],[1,3]],160),test(4,[[1,2],[1,3]],24)]
}
console.log(JSON.stringify(search(),null,2));
