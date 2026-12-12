function run(){
const mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,abs=x=>x<0n?-x:x,gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){[a,b]=[b,a%b]}return a};
const factors=[[[1n,2n],[2n,3n]],[[1n,10n],[15n,28n]],[[3n,100n],[215n,232n]]];
const scalars=[[9n,1n,8n,10n],[7063n,16533n,1n,4509n],[1001390441n,1n,224243188n,112121594n]],pairs=[[2,3],[1,3],[2,3]],tail=[[4n,1n],[10n,3n],[20n,1n],[100000n,11n]];
const prime=p=>{if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true};
for(let f of [...factors.flat(),...tail])if(!prime(norm(f)))throw Error("not prime");
function stats(P,T){let K=new Set(),g=0n,rad=0n,pinMin=P.length,pinMax=0,fmax=0,pincoll=0,coll=0,part=new Map();
if(new Set(P.map(z=>z.join(","))).size!==P.length)throw Error("dup");
for(let i=0;i<P.length;i++){
 let a=P[i],f=new Map();if(norm(a)>rad)rad=norm(a);
 for(let j=0;j<P.length;j++){let b=P[j],l=norm([a[0]+b[0],a[1]+b[1]]);if(!l)throw Error("overlap");K.add(l);g=gcd(g,l);f.set(l,(f.get(l)||0)+1);
 let d=(i^j)&((1<<T.length)-1);let prior=part.get(l);if(prior!==undefined&&prior!==d)throw Error("support collision");part.set(l,d);
 for(let k=0;k<T.length;k++)if((l%norm(T[k])===0n)!==((d&(1<<(T.length-1-k)))===0))throw Error("support decoding");
 }
 pinMin=Math.min(pinMin,f.size);pinMax=Math.max(pinMax,f.size);if(f.size<P.length)pincoll++;for(let v of f.values()){fmax=Math.max(fmax,v);coll+=v*(v-1)/2}
}return {K:K.size,gcd:String(g),radius2:String(rad),pinMin,pinMax,fmax,pincoll,coll}}
function lift(P,f){return P.flatMap(a=>[mul(a,f),mul(a,conj(f))])}
function tuples(P){let C=new Set();for(let a of P)for(let b of P){let c=mul(a,conj(b));C.add([norm(a)+norm(b),...c].join(","))}return C.size}
function block(b,control){let S=scalars[b].slice(),[i,j]=pairs[b];if(control)[S[i],S[j]]=[S[j],S[i]];return Array.from({length:4},(_,w)=>mul(w&1?conj(factors[b][0]):factors[b][0],w&2?conj(factors[b][1]):factors[b][1]).map(x=>x*S[w]))}
let rows=[];
for(let h=1;h<=3;h++){let A=[[1n,0n]],C=[[1n,0n]],Q=1n;
 for(let b=0;b<h;b++){let u=block(b,false),v=block(b,true),[i,j]=pairs[b];if(norm([u[0][0]+u[i][0],u[0][1]+u[i][1]])!==norm([u[0][0]+u[j][0],u[0][1]+u[j][1]]))throw Error("seed");A=A.flatMap(a=>u.map(z=>mul(a,z)));C=C.flatMap(a=>v.map(z=>mul(a,z)));for(let f of factors[b])Q*=norm(f)}
 let baseA=stats(A,[]),baseC=stats(C,[]),ca=tuples(A),cc=tuples(C);
 for(let k=0;k<=tail.length;k++){
  if(k){let p=norm(tail[k-1]);if(A.some(a=>norm(a)%p===0n)||C.some(a=>norm(a)%p===0n))throw Error("tail prime divides base");A=lift(A,tail[k-1]);C=lift(C,tail[k-1]);Q*=p}
  let a=stats(A,tail.slice(0,k)),c=stats(C,tail.slice(0,k)),ea=baseA.K+(3**k-1)/2*ca,ec=baseC.K+(3**k-1)/2*cc;
  if(a.K>ea||c.K>ec||a.radius2!==c.radius2)throw Error("envelope");
  rows.push({h,k,n:A.length,Q:String(Q),constructed:a,control:c,gain:c.K-a.K,tupleA:ca,tupleC:cc,genericA:ea,genericC:ec,subperiod:BigInt(a.radius2)<Q*Q});
 }
}
return {factors:factors.map(x=>x.map(z=>z.map(String))),scalars:scalars.map(z=>z.map(String)),pairs,tail:tail.map(z=>z.map(String)),rows};
}
console.log(JSON.stringify(run(),null,2));
