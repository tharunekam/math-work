function directRecount(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],gcd=(a,b)=>b?gcd(b,a%b):a;
function block(lo,m){let out=[];for(let p=lo;out.length<m;p++){if(p%4!==1)continue;let ok=true;for(let d=2;d*d<=p;d++){if(p%d===0){ok=false;break}}if(!ok)continue;for(let a=1;a*a<p;a+=2){let b=Math.sqrt(p-a*a);if(Number.isInteger(b)){out.push([BigInt(p),[BigInt(a),BigInt(b)]]);break}}}return out}
function recount(mode,ts,u,variable){
let k=ts.length,offsets=ts.map((_,j)=>5*ts.slice(0,j).reduce((a,b)=>a+b,0)),factors=ts.flatMap((t,j)=>block([101,1009,10009,100003,1000009][j],5*t)),words=[];for(let a=0;a<5;a++)for(let b=0;b<5;b++)words.push(Array.from({length:k},(_,j)=>(a+b*j)%5));
function points(color){let out=[];for(let wi=0;wi<words.length;wi++){let w=words[wi],s=w.flatMap((c,j)=>Array.from({length:ts[j]},(_,r)=>offsets[j]+ts[j]*c+r)),count=mode==="flip"?2**k:variable?4:1;for(let v=0;v<count;v++){let signs=new Map(),pos=0;for(let j=0;j<k;j++)for(let r=0;r<ts[j];r++,pos++){let sig=mode==="flip"?(r===0?(v>>j)&1:color):variable?((v>>(pos%2))&1)^((wi+Math.floor(pos/2)+color*(pos%3===0?1:0))%2):color;signs.set(s[pos],sig)}let z=[1n,0n];for(let p=0;p<factors.length;p++){let [q,g]=factors[p];z=mul(z,signs.has(p)?(signs.get(p)?conj(g):g):[q,0n])}out.push(color?[-z[1],z[0]]:z.map(x=>BigInt(u)*x))}}return out}
let A=points(0),B=points(1),D=new Set(),G=0n;if(new Set([...A,...B].map(x=>x.join(","))).size!==A.length+B.length)throw Error("not distinct");for(let a of A)for(let b of B){let x=a[0]-b[0],y=a[1]-b[1],N=x*x+y*y;D.add(N);G=gcd(G,N)}return {mode,ts,u,variable,n:A.length,K:D.size,gcd:G.toString()}
}
return [...[false,true].flatMap(v=>[1,3,5,7].map(u=>recount("code",[2,2,2,2,2],u,v))),...[ [1,2,3],[1,2,3,4]].flatMap(ts=>[1,3].map(u=>recount("flip",ts,u,true)))]
}
console.log(JSON.stringify(directRecount(),null,2));
