"use strict";
const R=16889935468n;
function mod(x,m){return (x%m+m)%m;}
function inverse(a,m){
 let t=0n,nt=1n,b=m,nb=mod(a,m);while(nb){const q=b/nb;[t,nt]=[nt,t-q*nt];[b,nb]=[nb,b-q*nb];}
 if(b!==1n)throw Error("nonunit inversion");return mod(t,m);
}
function orderElement(x,y,p){
 let X=x,Y=y,n=1;
 const xs=[null];while(true){
  xs.push(Number(mod(X*inverse(x,p),p)));
  if(X===x&&mod(y+Y,p)===0n)return {order:n+1,residues:xs};
  let slope;if(X===x){if(Y!==y)throw Error("group");slope=mod(3n*x*x*inverse(2n*y,p),p);}
  else slope=mod((Y-y)*inverse(X-x,p),p);
  const nextX=mod(slope*slope-x-X,p);Y=mod(slope*(x-nextX)-y,p);X=nextX;
  n++;if(n>2*Number(p)+8)throw Error("finite order");
 }
}
function roots(R,p){const a=[];for(let j=0n;j<p;j++)if(mod(j**3n-R,p)===0n)a.push(j);return a;}
function liftRoot(e,p,depth){
 let m=p;for(let d=1;d<depth;d++){let f=(e**3n-R)/m;e+=m*mod(-f*inverse(3n*e*e,p),p);m*=p;}
 if(mod(e**3n-R,m)!==0n)throw Error("root lift");return e;
}
function formalUnits(h,p,e,o,L){
 const depth=4,m=p**BigInt(depth),t=liftRoot(e,p,depth);
 const x=mod(t*(t-h),m),y=mod(t*(t-h)**2n,m),b=mod(-h*t*t*(t-h)**3n,m);
 if(mod(y*y-x**3n-b,m)!==0n)throw Error("curve");
 let X=x,Y=y;
 // Walk to (o-1)Q through affine unit denominators. The last addition uses -x/y directly.
 for(let n=1;n<o-1;n++){
  const slope=n===1?mod(3n*x*x*inverse(2n*y,m),m):mod((Y-y)*inverse(X-x,m),m);
  const nextX=mod(slope*slope-x-X,m);
  Y=mod(slope*(x-nextX)-y,m);X=nextX;
 }
 const dx=mod(X-x,m),dy=mod(Y-y,m);
 if(dx%p!==0n||dy%p===0n)throw Error("last line");
 const F=mod(dy*dy-(X+x)*dx**2n,m);
 const G=mod(dy*(x*dx**2n-F)-y*dx**3n,m);
 const z=mod(-dx*F*inverse(G,m),m);
 let val=0,u=z;while(val<depth&&u%p===0n){u/=p;val++;}
 if(val===depth||BigInt(L/o)%p===0n)throw Error("precision/multiple");
 const tau=mod(u*BigInt(L/o),p),slope=mod(2n*y*inverse(x,p)*tau,p);
 const pole=mod(inverse(x*tau*tau,p),p);
 return {eta:Number(e),order:o,zOrderModP2:Number(z%(p*p)),formalValuation:val,tau:Number(tau),
  derivativePlus:Number(slope),derivativeMinus:Number(mod(-slope,p)),poleLeadingUnit:Number(pole)};
}
const gcd=(a,b)=>b?gcd(b,a%b):a;
function certificate(h,p){
 h=BigInt(h);p=BigInt(p);const er=roots(R,p);if(er.length!==3||mod(6n*h*R*(R-h**3n),p)===0n)throw Error("not good split");
 const finite=er.map(e=>orderElement(mod(e*(e-h),p),mod(e*(e-h)**2n,p),p));
 const L=finite.reduce((s,g)=>s/gcd(s,g.order)*g.order,1),res=[];
 for(let n=0;n<L;n++){
  const vs=finite.map(t=>t.residues[n%t.order]);
  if(vs.every(x=>x===vs[0]))res.push(n);
 }
 return {h:Number(h),p:Number(p),L,residueClasses:res,embeddings:er.map((e,j)=>formalUnits(h,p,e,finite[j].order,L))};
}
function reductionOrders(row){
 const p=BigInt(row.p),h=BigInt(row.h);
 return row.embeddings.map(i=>{
   const e=BigInt(i.eta),b=mod(-h*e*e*(e-h)**3n,p),members=new Uint8Array(row.p);
   for(let y=0n;y<p;y++)members[Number(y*y%p)]++;
   let total=1;for(let x=0n;x<p;x++)total+=members[Number(mod(x**3n+b,p))];
   return total;
 });
}

const out=[[57,1117],[868,613],[57,277],[868,541]].map(([h,p])=>{
 const row=certificate(h,p);return {...row,reducedGroupOrders:reductionOrders(row)};
});
console.log(JSON.stringify(out,null,2));
