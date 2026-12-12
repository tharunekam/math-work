function experiment(){
const norm=([x,y])=>x*x+y*y, mul=([x,y],[u,v])=>[x*u-y*v,x*v+y*u],conj=([x,y])=>[x,-y],neg=([x,y])=>[-x,-y],rot=([x,y])=>[-y,x],gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const seeds=[[1,2],[3,2],[1,4],[5,2],[7,4],[-1,8]], buffers=[[1,6],[5,4],[7,2],[5,6],[3,8],[5,8]].map(a=>a.map(BigInt)); // norms 37,41,53,61,73,89
const cases=[];
for(const [u,v] of seeds)for(const mult of [2,4]){
 const D=u*u+v*v,R=mult*D,groups=new Map();
 for(let x=-R+(R%2);x<=R;x+=2)for(let y=-R+(R%2===0?1:0);y<=R;y+=2){
  if(x*x+y*y>R*R)continue;
  const L=D*(1+x*x+y*y)-2*((u*u-v*v)*x+2*u*v*y);
  if(gcd(BigInt(L),BigInt(D))!==1n)continue;
  if(!groups.has(L))groups.set(L,[]);
  groups.get(L).push([x,y]);
 }
 let best=[],label=0;
 for(const [L,cs] of groups){const ss=new Set(),cc=[];for(const c of cs){const k=c.join(","),j=c.map(x=>-x).join(",");if(!ss.has(j)){ss.add(k);cc.push(c)}}if(cc.length>best.length||(cc.length===best.length&&L<label)){best=cc;label=L}}
 if(best.length<3)continue;
 const gamma=[BigInt(u),BigInt(v)],cs=best.map(c=>c.map(BigInt));
 for(const g of [2,3,4,5]){
  let words=[[1n,0n]];for(const b of buffers.slice(0,g))words=words.flatMap(a=>[mul(a,b),mul(a,conj(b))]);
  const Q=BigInt(D)*norm(words[0]),casesPair=[];
  for(const control of [false,true]){
   const A=[],witness=[];
   for(const b of words){
    const pin=mul(b,gamma),tag=mul(b,conj(gamma)),idx=A.length;
    A.push(pin,neg(pin)); const js=[];
    for(const c0 of cs){const c=control?conj(c0):c0,z=neg(rot(mul(tag,c)));js.push(A.length);A.push(z,neg(z))}
    witness.push([idx,js]);
   }
   const B=A.map(rot),aset=new Set(A.map(String)),bset=new Set(B.map(String));
   if(aset.size!==A.length||bset.size!==B.length||B.some(b=>aset.has(String(b)))){casesPair.push(null);continue}
   let G=0n,R2=0n,K=new Set(),allPairs=0,triples=0,designated=0,maxFiber=0;
   const matrix=A.map(a=>B.map(b=>{const d=norm([a[0]-b[0],a[1]-b[1]]);K.add(d);G=gcd(G,d);allPairs++;return d}));
   for(const a of A)if(norm(a)>R2)R2=norm(a);
   for(const row of matrix){const f=new Map();for(const d of row)f.set(d,(f.get(d)||0)+1);for(const m of f.values()){maxFiber=Math.max(maxFiber,m);triples+=m*(m-1)*(m-2)/6}}
   for(const [i,js] of witness){const s=new Set(js.map(j=>matrix[i][j]));if(s.size===1){designated++;if(!control&&matrix[i][js[0]]!==BigInt(label)*norm(words[0]))throw Error("closed form")}}
   if(!control&&designated!==words.length)throw Error("missing witness");
   casesPair.push({n:A.length,K:K.size,gcd:String(G),Q:String(Q),radius2:String(R2),subperiod:R2<Q*Q,edges:allPairs,triples,maxFiber,designated});
  }
  if(casesPair.every(Boolean))cases.push({gamma:[u,v],D,mult,R,label,cs:best,g,constructed:casesPair[0],control:casesPair[1]});
 }
}
return cases;
}
console.log(JSON.stringify(experiment(),null,2));
