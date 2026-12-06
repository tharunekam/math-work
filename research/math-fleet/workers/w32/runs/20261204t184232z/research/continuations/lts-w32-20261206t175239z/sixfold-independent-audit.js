// Independent direct modular predicates and BigInt actual coordinate recount.
const blocks=[[7,13,19],[31,37,43]],P=85276009,M=1729,Lmax=50000;
const gcd=(a,b)=>b?gcd(b,a%b):a;
function covered(a,b,block){let u=a*a+3*b*b,v=3*a*b;return [u-v,u,u+v].every(d=>block.some(p=>d%p===0))}
const table=Array.from({length:M},(_,b)=>gcd(b,M)===1?Array.from({length:M-1},(_,i)=>i+1).filter(a=>gcd(a,M)===1&&covered(a,b,blocks[0])):[]);
let directTests=0, E=[];
for(let b=1;b<=Lmax;b++){if(gcd(b,P)!==1)continue;for(const r of table[b%M])for(let a=r;a<=Lmax;a+=M){if(gcd(a,P)!==1)continue;directTests++;if(covered(a,b,blocks[1]))E.push([a,b])}}
function permutations(){let out=[];for(let a=1;a<6;a++)for(let b=1;b<6;b++)for(let c=1;c<6;c++)for(let d=1;d<6;d++)for(let e=1;e<6;e++)if(new Set([a,b,c,d,e]).size===5)out.push([a,b,c,d,e]);return out}
let counts=new Map(),ps=permutations();
for(const p of ps)for(const q of ps){let code=0;for(let i=4;i>=0;i--)code=6*code+(p[i]-q[i]+6)%6;counts.set(code,(counts.get(code)||0)+1)}
let overlap={0:7776-counts.size};for(const [c,n] of counts)if(c!==0)overlap[n]=(overlap[n]||0)+1;
function orbit(x,y){let o=[];for(let i=0;i<6;i++){o.push([BigInt(x),BigInt(y)]);[x,y]=[x-y,x]}return o}
function actual(A,B){let pointsA=A.flatMap(a=>orbit(a,0)),pointsB=B.flatMap(b=>orbit(2*b,b)),h=new Map();if(new Set([...pointsA,...pointsB].map(String)).size!==pointsA.length+pointsB.length)throw Error("overlap");for(const [a,b] of pointsA)for(const [c,d] of pointsB){let x=a-c,y=b-d,n=x*x-x*y+y*y;if(!blocks.every(block=>block.some(p=>n%BigInt(p)===0n)))throw Error("coverage");h.set(n,(h.get(n)||0)+1)}let g=[...h.keys()].reduce((a,b)=>gcd(a,b),0n);return {k:h.size,primitive:g===1n,hist:[...h].sort((a,b)=>a[0]<b[0]?-1:1).map(([n,c])=>[String(n),c])}}
let scopes=[];
for(const L of [1000,5000,20000,50000]){let edges=E.filter(([a,b])=>a<=L&&b<=L),A=new Map(),B=new Map();for(const [a,b] of edges){if(!A.has(a))A.set(a,[]);if(!B.has(b))B.set(b,[]);A.get(a).push(b);B.get(b).push(a)}let rightPairs=new Map(),leftWedges=0,rectangles=0,primitive=0,triples=0,primitiveHist={},mixedPairs=0;
for(const ns of B.values())leftWedges+=ns.length*(ns.length-1)/2;
for(const [a,bs] of A){bs.sort((a,b)=>a-b);for(let i=0;i<bs.length;i++)for(let j=i+1;j<bs.length;j++){let key=bs[i]*L+bs[j];if(!rightPairs.has(key))rightPairs.set(key,[]);rightPairs.get(key).push(a)}}
for(const [key,as] of rightPairs){const d=(key-1)%L+1,c=(key-d)/L;as.sort((a,b)=>a-b);for(let i=0;i<as.length;i++)for(let j=i+1;j<as.length;j++){rectangles++;let s=actual([as[i],as[j]],[c,d]);mixedPairs+=144;if(s.primitive){primitive++;primitiveHist[s.k]=(primitiveHist[s.k]||0)+1;}for(let k=j+1;k<as.length;k++)for(const b of A.get(as[i]))if(b>d&&A.get(as[j]).includes(b)&&A.get(as[k]).includes(b)){triples++;actual([as[i],as[j],as[k]],[c,d,b]);mixedPairs+=324}}}
scopes.push({L,edges:edges.length,leftWedges,rectangles,primitive,primitiveHist,triples,mixedPairs})}
console.log(JSON.stringify({directTests,overlap,scopes,witness6:actual([382],[295]),witness12:actual([1606,6732],[1975,4580])},null,2));
