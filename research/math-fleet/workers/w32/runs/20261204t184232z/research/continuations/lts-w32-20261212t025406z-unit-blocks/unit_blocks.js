function experiment(){
const gcd=(a,b)=>{a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a};
const pop=x=>{let k=0;while(x){k+=x&1;x>>=1}return k};
let out=[];
for(let g=3;g<=8;g++){
let Q=1n,rows=[],primes=[5,13,17,29,37,41,53,61,73,89,97,101,109,113,137,149,157,173];
for(let i=0;i<g;i++){
let p=BigInt(primes.find(p=>Q%BigInt(p)!==0n)),k=BigInt(2*i+10),a;
while(true){a=2n*Q*k;if((a*a+1n)%p===0n)break;k++}
let q=a*a+1n;if(gcd(q,Q)!==1n||q<=4n*BigInt(i*i)*Q*Q)throw Error("separation");
rows.push({a,q,p});Q*=q;
}
let vectors=rows.map(({a,q})=>[(a*a-1n)*(Q/q),2n*a*(Q/q)]);
const points=Array.from({length:1<<g},(_,w)=>{let x=0n,y=0n;for(let i=0;i<g;i++)if(w>>i&1){x+=vectors[i][0];y+=vectors[i][1]}return [x,y]});
const pkey=([x,y])=>`${x},${y}`;
if(new Set(points.map(pkey)).size!==points.length)throw Error("point collision");
let all=points.map((_,i)=>i);
let ev=all.filter(i=>pop(i)%2===0),od=all.filter(i=>pop(i)%2===1);
let layer=all.filter(i=>pop(i)===Math.floor(g/2));let h=Math.floor(layer.length/2);
for(const [kind,A,B] of [["parity",ev,od],["layer",layer.slice(0,h),layer.slice(h,2*h)]]){
let D=new Set(),globalGcd=0n,minPin=B.length,maxPin=0,maxFiber=0,singletons=0;
for(let a of A){let pin=new Map();for(let b of B){
let dx=points[a][0]-points[b][0],dy=points[a][1]-points[b][1],d=dx*dx+dy*dy;
if(d===0n)throw Error("zero");
let key=d.toString();D.add(key);globalGcd=gcd(globalGcd,d);pin.set(key,(pin.get(key)||0)+1);
if(pop(a^b)===1){if(d!==Q*Q)throw Error("unit");singletons++}
}minPin=Math.min(minPin,pin.size);maxPin=Math.max(maxPin,pin.size);maxFiber=Math.max(maxFiber,...pin.values());}
if(kind==="parity"&&D.size!==1+(3**g-(-1)**g)/4-g)throw Error("palette");
if(kind==="layer"&&minPin!==B.length)throw Error("injectivity");
let bound=0n;if(kind==="layer"){for(const w of [...A,...B]){let x=points[w][0]-BigInt(Math.floor(g/2))*Q,y=points[w][1];let t=x*x+y*y;if(t>bound)bound=t}}
out.push({g,kind,n:A.length,K:D.size,minPin,maxPin,maxFiber,singletons,gcd:globalGcd.toString(),Qdigits:Q.toString().length,subperiod10:kind==="layer"&&100n*bound<Q*Q,rows:rows.map(({a,q,p})=>({a:a.toString(),q:q.toString(),p:p.toString()}))});
}
}
return out;
}
console.log(JSON.stringify(experiment(),null,2));
