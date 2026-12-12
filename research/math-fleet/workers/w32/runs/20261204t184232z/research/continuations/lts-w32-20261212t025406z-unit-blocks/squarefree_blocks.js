function squarefreeExperiment(){
const norm=([a,b])=>a*a+b*b, mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c], conj=([a,b])=>[a,-b], add=([a,b],[c,d])=>[a+c,b+d], scale=([a,b],k)=>[a*k,b*k], sub=(a,b)=>add(a,scale(b,-1n));
const gcd=(a,b)=>{while(b){let c=a%b;a=b;b=c}return a<0n?-a:a};
const prime=p=>{if(p<2)return false;for(let d=2;d*d<=p;d++)if(p%d===0)return false;return true};
const gauss=p=>{for(let a=1;a*a<p;a++){let b=Math.floor(Math.sqrt(p-a*a));if(a*a+b*b===p)return [BigInt(a),BigInt(b)]}throw Error("no Gaussian split")};
const pop=x=>{let k=0;while(x){k+=x&1;x>>=1}return k};
let rows=[],Q=1n,last=2;
for(let i=0;i<7;i++){
let q=1n,alpha=[1n,0n],ps=[],p=4*Math.ceil(2*last/4)+1;
while(q<=4n*BigInt(i*i)*Q*Q||ps.length<2){
if(prime(p)){let z=gauss(p);if(norm(z)!==BigInt(p))throw Error("split norm");q*=BigInt(p);alpha=mul(alpha,z);ps.push(p);last=p}
p+=4;
}
if(norm(alpha)!==q||gcd(q,Q)!==1n)throw Error("block");
rows.push({alpha,q,ps});Q*=q;
}
let result=[];
for(let g=3;g<=7;g++){
let R=rows.slice(0,g),Q=R.reduce((s,r)=>s*r.q,1n),c=R.reduce((s,r)=>mul(s,conj(r.alpha)),[1n,0n]);
let W=R.map((r,i)=>R.reduce((s,t,j)=>mul(s,i===j?t.alpha:conj(t.alpha)),[1n,0n]));
let V=R.map(r=>scale(mul(r.alpha,r.alpha),Q/r.q)); // Q*u_i, equals W_i * prod(alpha_i)
if(W.some((w,i)=>norm(w)!==Q||sub(mul(w,conj(c)),V[i]).some(t=>t!==0n)))throw Error("norm scale");
let points=Array.from({length:1<<g},(_,w)=>W.reduce((s,v,i)=>(w>>i&1)?add(s,v):s,[0n,0n]));
if(new Set(points.map(v=>v.join(","))).size!==points.length)throw Error("distinct");
let all=points.map((_,i)=>i),ev=all.filter(i=>pop(i)%2===0),od=all.filter(i=>pop(i)%2===1),layer=all.filter(i=>pop(i)===Math.floor(g/2)),h=Math.floor(layer.length/2);
let sparse=ev.filter((_,i)=>i%3===0),n=sparse.length;
for(let [kind,A,B] of [["parity",ev,od],["layer",layer.slice(0,h),layer.slice(h,2*h)],["sparse",sparse,od.filter((_,i)=>i%3===0).slice(0,n)]]){
let labels=new Set(),keys=new Map(),gcdD=0n,minPin=B.length,edges=0,checks=0,unit=0,activeNondiv=0;
for(let a of A){let pin=new Set();for(let b of B){
let D=norm(sub(points[a],points[b])),raw=V.reduce((s,v,i)=>add(s,scale(v,BigInt((a>>i&1)-(b>>i&1)))),[0n,0n]);
if(norm(raw)!==Q*D||D===0n)throw Error("replay");
let word=Array.from({length:g},(_,i)=>(a>>i&1)-(b>>i&1)),max=word.findLastIndex(x=>x!==0),size=pop(a^b);
let key=size===1?"unit":word.map(x=>x*word[max]).join(",");
let ds=D.toString();if(keys.has(ds)&&keys.get(ds)!==key)throw Error("unexpected collision");keys.set(ds,key);
for(let i=0;i<g;i++){if(word[i]===0||size===1){if(D%R[i].q!==0n)throw Error("missing block")};checks++}
if(size>1){if(D%R[max].q===0n)throw Error("largest active block");activeNondiv++}else{if(D!==Q)throw Error("unit norm");unit++}
labels.add(ds);pin.add(ds);gcdD=gcd(gcdD,D);edges++;
}minPin=Math.min(minPin,pin.size)}
let radius2=[...A,...B].reduce((s,i)=>norm(points[i])>s?norm(points[i]):s,0n);
if(kind==="parity"&&(gcdD!==1n||labels.size!==1+(3**g-(-1)**g)/4-g))throw Error("parity");
if(kind==="layer"&&minPin!==B.length)throw Error("layer pin");
result.push({g,kind,n:A.length,K:labels.size,minPin,edges,checks,unit,activeNondiv,gcd:gcdD.toString(),radius10:100n*radius2<Q*Q,primes:R.reduce((s,t)=>s+t.ps.length,0),Qdigits:Q.toString().length});
}}
return {blocks:rows.map(r=>({ps:r.ps,q:r.q.toString(),alpha:r.alpha.map(String)})),result};
}
console.log(JSON.stringify(squarefreeExperiment(),null,2));
