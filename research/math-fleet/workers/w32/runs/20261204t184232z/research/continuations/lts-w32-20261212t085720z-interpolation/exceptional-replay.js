const expected = require('./exceptional.json');
function replay(expected){
const norm=([x,y])=>x*x+y*y,conj=([x,y])=>[x,-y],mul=([x,y],[a,b])=>[x*a-y*b,x*b+y*a],sub=([x,y],[a,b])=>[x-a,y-b],pow=(z,n)=>{let a=[1n,0n];while(n--){a=mul(a,z)}return a},gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a};
const factors=new Map([[5,[1n,2n]],[13,[2n,3n]],[101,[1n,10n]],[1009,[15n,28n]],[10009,[3n,100n]]]);
let fibers=0,nontrivial=0,triangleCertificates=0,edgeChecks=0,idealChecks=0,fieldChecks=0,strictCases=0,normalizedPrimitive=0;
let rows=[];
for(let row of expected.rows){
 let fs=row.primes.map(p=>factors.get(p)),T=fs.reduce(mul,[1n,0n]),Q=norm(T),r=row.r,v=[1n,Q*Q],w0=2n*T[0];
 let U=[[1n,0n]];
 for(let j=0;j<=r;j++){let w=mul([w0,0n],mul(pow(v,j),pow(conj(v),r-j))),z=mul(sub(w,T),T);if(z.some(x=>x%Q!==0n))throw Error("not integral");U.push(z.map(x=>x/Q));}
 let cases=[];
 for(let control of [false,true]){
 let base=U.map((z,i)=>control&&i%2?conj(z):z),R2=base.reduce((a,z)=>a>norm(z)?a:norm(z),0n),P=[];
 for(let i=0;i<base.length;i++)for(let word=0;word<2**fs.length;word++){let z=fs.reduce((a,f,j)=>mul(a,word&(1<<j)?conj(f):f),base[i]);P.push({z,i,word,norm:norm(z)})}
 let palette=new Set(),pinned=0,g=0n,designated=new Map(),cross=0,ideals=0;
 let parity=P[0].z.map(x=>((x%2n)+2n)%2n);
 for(const a of P){if(a.z.some((x,j)=>((x%2n)+2n)%2n!==parity[j]))throw Error("parity");
 let hist=new Map();
 for(const b of P){
  const L=a.norm+b.norm+2n*(a.z[0]*b.z[0]+a.z[1]*b.z[1]);if(L<=0n)throw Error("overlap");
  let D=a.word^b.word;for(let j=0;j<fs.length;j++){let p=norm(fs[j]);if((L%p===0n)!==(!(D&(1<<j))))throw Error("support");fieldChecks++}
  palette.add(L);g=gcd(g,L);let arr=hist.get(L)??[];if(arr.length&&arr[0].word!==b.word)throw Error("word");
  if(arr.length&&D){cross++;let dz=sub(base[b.i],base[arr[0].i]);for(let j=0;j<fs.length;j++)if(D&(1<<j)){let p=norm(fs[j]);let f=a.word&(1<<j)?conj(fs[j]):fs[j];if(mul(dz,conj(f)).some(x=>x%p))throw Error("ideal");ideals++}}
  arr.push(b);hist.set(L,arr);edgeChecks++;
  if(a.i===0&&a.word===0&&b.word===2**fs.length-1&&b.i!==0)designated.set(L,(designated.get(L)||0)+1);
 }
 for(let arr of hist.values()){
 let m=arr.length,D=a.word^arr[0].word,PD=fs.reduce((x,f,j)=>D&(1<<j)?x*norm(f):x,1n);fibers++;pinned=Math.max(pinned,m);if(PD>4n*R2){strictCases++;if(m!==1)throw Error("injectivity");}
 let t=BigInt(Math.floor((m-1)/2));if(t*t*t*PD>128n*R2)throw Error("convex capacity");
 if(m>1){nontrivial++;for(let i=1;i<arr.length;i++){let dz=sub(base[arr[i].i],base[arr[0].i]);if(norm(dz)%PD)throw Error("norm ideal");}
 if(m>=3){let X=base[arr[0].i],Y=base[arr[1].i],Z=base[arr[2].i],v=sub(Y,X),w=sub(Z,X),det=v[0]*w[1]-v[1]*w[0];if(!det||det%PD)throw Error("triangle determinant");triangleCertificates++;}
 }
 }
 }
 if(g!==4n)throw Error("gcd");normalizedPrimitive++;
 let observed={n:P.length,K:palette.size,gcd:String(g),radius2:String(R2*Q),maxfiber:pinned,designated:designated.size,designated_max:Math.max(...designated.values()),off_tail_duplicate_edges:cross,ideal_checks:ideals};
 let exp=control?row.control:row.constructed;
 if(JSON.stringify(observed)!==JSON.stringify(exp))throw Error("replay mismatch");
 idealChecks+=ideals;cases.push(observed);
 }
 rows.push({primes:row.primes,r,constructed:cases[0],control:cases[1]});
}
return {rows,edgeChecks,fieldChecks,fibers,nontrivial,triangleCertificates,idealChecks,strictCases,normalizedPrimitive};
}
console.log(JSON.stringify(replay(expected),null,2));
