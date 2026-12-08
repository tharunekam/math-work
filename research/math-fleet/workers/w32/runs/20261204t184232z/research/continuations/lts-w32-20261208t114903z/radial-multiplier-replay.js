function replay(){
 const N=([x,y])=>x*x+y*y, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u], conj=([x,y])=>[x,-y], sub=([x,y],[u,v])=>[x-u,y-v], dot=([x,y],[u,v])=>x*u+y*v, prod=a=>a.reduce((x,y)=>x*y,1n), check=(x,s)=>{if(!x)throw Error(s)}, gcd=(a,b)=>b===0n?a:gcd(b,a%b);
 const split=p=>{for(let d=2n;d*d<=p;d++)check(p%d!==0n,"prime");for(let x=1n;x*x<p;x++)for(let y=1n;x*x+y*y<=p;y++)if(x*x+y*y===p)return[x,y];throw Error("split")};
 const disk=T=>{let a=[];for(let y=-T;y<=T;y++)for(let x=-T;x<=T;x++)if(x*x+y*y>0&&x*x+y*y<=T)a.push([BigInt(x),BigInt(y)]);return a};
 const cases=[[4,[13,17,29],[101,109,113]],[9,[17,29,37],[101,109,113]],[25,[29,37,41],[101,109,113]],[49,[61,73,89],[229,233,241]],[81,[89,97,101],[401,409,421]]];
 const A=[[0,0],[0,1],[1,2],[2,0]],B=[[0,2],[1,0],[1,1],[2,2]],expected=[288,1336,9390,32222,91645],results=[];
 for(const [T,P,R] of cases){
  const ps=[5,...P,...R].map(BigInt),F=ps.map(split),q=prod(ps),word=([j,k])=>[(j+k)%2===0?1:-1,...[0,1,2].map(i=>i===j?-1:1),...[0,1,2].map(i=>i===k?-1:1)],conf=(s,t)=>prod(ps.filter((p,i)=>s[i]!==t[i])),ws=[...A,...B].map(word);
  let dmin=q;for(let i=0;i<ws.length;i++)for(let j=i+1;j<ws.length;j++){let d=conf(ws[i],ws[j]);if(d<dmin)dmin=d}
  check(dmin>BigInt(Math.max(T*T,4*T)),"code threshold");
  const U=disk(T),mk=ww=>ww.flatMap(w=>{let s=word(w),alpha=F.map((g,i)=>s[i]===1?g:conj(g)).reduce(mul,[1n,0n]);return U.map(u=>({s,u,z:mul(alpha,u)}))}),X=mk(A),Y=mk(B),n=X.length,rows=new Map([...X,...Y].filter(a=>N(a.u)===1n).map(a=>[a,new Set()]));
  check(n===Y.length&&new Set([...X,...Y].map(a=>String(a.z))).size===2*n,"disjoint");
  let G=0n,erasures=0,checks=0,wild=0,maxN=0n;const pal=new Set(),alt=new Set(),minCov=[3,3];
  for(const a of [...X,...Y]){check(N(a.z)===q*N(a.u),"norm");if(N(a.z)>maxN)maxN=N(a.z);if(N(a.u)%5n===0n)wild++}
  for(const a of X)for(const b of Y){
   const d=N(sub(a.z,b.z)),e=N(a.z)+N(b.z)-2n*dot(a.z,b.z);check(d===e&&d>0n,"actual distance");pal.add(d);alt.add(e);G=gcd(G,d);rows.get(a)?.add(d);rows.get(b)?.add(d);
   let er=1n,c=[0,0];for(let i=0;i<ps.length;i++){let p=ps[i],op=a.s[i]!==b.s[i],div=d%p===0n;if(!op)check(div,"coverage");if(op&&div){er*=p;erasures++}if(i&&div)c[Math.floor((i-1)/3)]++;checks++}
   check(N(a.u)*N(b.u)%er===0n,"erasure");for(let j=0;j<2;j++){check(c[j]>=1,"block");minCov[j]=Math.min(c[j],minCov[j])}
  }
  check(pal.size===expected[results.length]&&alt.size===pal.size&&G===1n&&maxN*100n<q*q&&[...rows.values()].every(s=>s.size===n),"independent recount / primitive / injective");
  results.push({T,blocks:[P,R],n,K:pal.size,q:String(q),dmin:String(dmin),maxNorm:String(maxN),gcd:String(G),pairs:n*n,valuationTests:checks,erasures,multipliersNormDivisibleBy5:wild,unitPins:rows.size,minCover:minCov});
 }
 const a=[2n,1n],b=mul(a,[4n,2n]),c=mul(conj(a),[-3n,1n]);check(String(b)==="6,8"&&String(c)==="-5,5"&&N(sub(a,b))===65n&&N(sub(a,c))===65n,"small code witness");
 return {kind:"research-only actual integer mixed distances; independent enumeration",results,witness:{a:["2","1"],b:["6","8"],c:["-5","5"],D:65}};
}
console.log(JSON.stringify(replay(),null,2));
