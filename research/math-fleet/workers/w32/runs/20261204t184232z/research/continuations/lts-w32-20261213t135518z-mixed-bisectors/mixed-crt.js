// Exact integer mixed center/rectangle CRT experiments. Node.js or standalone JS.
const abs=x=>x<0n?-x:x;
const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b)[a,b]=[b,a%b];return a};
const mod=(x,m)=>(x%m+m)%m;
function inv(a,m){let u=1n,v=0n,b=m;a=mod(a,m);while(b){let q=a/b;[a,b]=[b,a-q*b];[u,v]=[v,u-q*v]}if(a!==1n)throw Error("inverse");return mod(u,m)}
const N=([x,y])=>x*x+y*y;
const dist=(a,b)=>N([a[0]-b[0],a[1]-b[1]]);
const prod=xs=>xs.reduce((a,b)=>a*b,1n);
const check=(x,m)=>{if(!x)throw Error(m)};
const choose2=m=>BigInt(m)*(BigInt(m)-1n)/2n;
function make(spec,n){
 const qs=spec.map(([p,e,t])=>BigInt(p)**BigInt(e)),P=prod(qs);
 const roots=qs.map(q=>{for(let i=1n;i<q;i++)if(mod(i*i+1n,q)===0n)return i;throw Error("not split")});
 const U=prod(qs.filter((q,i)=>spec[i][2]==="U")),V=prod(qs.filter((q,i)=>spec[i][2]==="V")),T=prod(qs.filter((q,i)=>spec[i][2]==="T"));
 const coeff=qs.map(q=>(P/q)*inv(P/q,q));
 function points(side){
  let words=[[0n,0n,[]]];
  for(let i=0;i<qs.length;i++){
   const q=qs[i],p=BigInt(spec[i][0]),typ=spec[i][2],cap=q<67n?q:67n;let loc=[];
   if(typ==="T")loc=side===0?[[0n,0n],[1n,1n]]:[[0n,1n],[1n,0n]];
   else if((side===0&&typ==="U")||(side===1&&typ==="V"))loc=[[0n,0n]];
   else for(let j=1n;j<cap;j++)if(j%p)loc.push([j,0n],[0n,j]);
   words=words.flatMap(([x,y,tags])=>loc.map(([s,t],tag)=>[x+coeff[i]*mod((s+t)*inv(2n,q),q),y+coeff[i]*mod((s-t)*inv(2n*roots[i],q),q),[...tags,tag]]))
  }
  const center=x=>mod(x+P/2n,P)-P/2n;
  return words.map(([x,y,t])=>[center(x),center(y),t]).sort((a,b)=>N(a)<N(b)?-1:N(a)>N(b)?1:a[0]<b[0]?-1:a[0]>b[0]?1:a[1]<b[1]?-1:a[1]>b[1]?1:0).slice(0,n)
 }
 const A=points(0),B=points(1);check(A.length===n&&B.length===n,"quota");
 check(new Set([...A,...B].map(z=>z.slice(0,2).join(","))).size===2*n,"distinct");
 let r2=[...A,...B].reduce((a,b)=>N(b)>a?N(b):a,0n),L2=4n*r2;
 let pal=new Set(),G=0n,primeChecks=0;
 const D=A.map(a=>B.map(b=>{let d=dist(a,b);pal.add(d);G=gcd(G,d);for(let i=0;i<qs.length;i++){check(d%qs[i]===0n,"divisor");let p=BigInt(spec[i][0]);check((a[0]-b[0])%p!==0n||(a[1]-b[1])%p!==0n,"primitive residue");primeChecks++}return d}));
 function verify(X,Y,mat,u,v){
  const rect=qs.map((q,i)=>spec[i][2]==="T"?i:-1).filter(i=>i>=0);
  let E=0n,W={},repeated=0,singles=0,maxM=0,checks=0,counts=new Map(),maxFiber=0;
  for(const row of mat){let f=new Map();for(const d of row)f.set(d,(f.get(d)||0)+1);for(const m of f.values()){E+=choose2(m);maxFiber=Math.max(maxFiber,m)}}
  let E2=0n;
  for(let i=0;i<Y.length;i++)for(let j=i+1;j<Y.length;j++){
   let pins=[];for(let k=0;k<X.length;k++)if(mat[k][i]===mat[k][j])pins.push(X[k]);
   let m=pins.length;E2+=BigInt(m);if(!m)continue;maxM=Math.max(m,maxM);
   const q=prod(rect.filter(k=>Y[i][2][k]===Y[j][2][k]).map(k=>qs[k]));
   W[q]=(W[q]||0)+m;
   const h=[Y[j][0]-Y[i][0],Y[j][1]-Y[i][1]],g=gcd(...h),dir=h.map(x=>x/g);
   check(g%(q*v)===0n&&N(dir)%(q*v)===0n,"primitive direction norm");checks++;
   if(m===1){singles++;continue}
   repeated++;
   const ts=pins.map(a=>{let x=a[0]-pins[0][0],y=a[1]-pins[0][1];let t=dir[0]!==0n?y/dir[0]:-x/dir[1];check(x===-t*dir[1]&&y===t*dir[0]&&t%(q*u)===0n,"bisector progression");checks++;return t/(q*u)});
   const C=choose2(m),F=BigInt(Math.floor(m*m/4));
   check(L2**C >= (u*u*q*q*q*v)**C * (T/q)**(2n*(C-F)),"exact width inequality");checks++;
  }
  check(E===E2,"double count");
  const log=x=>Math.log(Number(x)),Delta=log(u)+.5*log(v)+log(T)-.5*log(L2);
  const bound=Delta>0?n/(1+((1.5-1/n)*log(T)+(.5-.5/n)*log(u))/Delta):null;
  if(bound!==null)check(pal.size+1e-8>=bound,"final bound");
  return {E:String(E),repeated,singles,maxM,maxFiber,checks,Delta,bound,weights:W}
 }
 const a=verify(A,B,D,U,V),b=verify(B,A,B.map((_,j)=>D.map(row=>row[j])),V,U);
 let gridA=[],gridB=[];const w=Math.ceil(Math.sqrt(2*n));for(let y=0;y<w;y++)for(let x=0;x<w;x++)((x+y)%2?gridB:gridA).push([BigInt(x),BigInt(y)]);
 if(gridA.length<n||gridB.length<n)throw Error("grid quota");
 let ctrl=new Set();for(let x of gridA.slice(0,n))for(let y of gridB.slice(0,n))ctrl.add(dist(x,y));
 return {spec,n,P:String(P),U:String(U),V:String(V),T:String(T),L2:String(L2),subperiod:L2<P*P,edges:n*n,K:pal.size,gcd:String(G),primeChecks,gridK:ctrl.size,A:a,B:b};
}
const cases=[
 [[[5,1,"U"],[13,1,"V"]],[4,8]],
 [[[5,1,"U"],[13,1,"V"],[17,1,"T"]],[4,8,16]],
 [[[5,1,"U"],[13,1,"V"],[17,1,"T"],[29,1,"T"]],[8,16,32]],
 [[[5,1,"U"],[13,1,"V"],[101,1,"T"],[109,1,"T"]],[8,16,32]],
 [[[5,2,"U"],[13,1,"V"],[17,1,"T"]],[8,16,32]],
 [[[5,1,"U"],[13,1,"V"],[17,1,"V"],[29,1,"T"]],[8,16]],
 [[[5,1,"U"],[13,1,"U"],[17,1,"V"],[29,1,"V"],[37,1,"T"]],[32,64,128]],
 [[[5,1,"U"],[13,1,"V"],[17,1,"T"],[29,1,"T"],[101,1,"T"],[109,1,"T"]],[32,64,128]]
];
const result=cases.flatMap(([spec,ns])=>ns.map(n=>make(spec,n)));
if(typeof console!=="undefined")console.log(JSON.stringify(result,null,2));
