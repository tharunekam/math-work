#!/usr/bin/env node
import {readFileSync} from "node:fs";

const N=210768n;

function mod(x,p) { return (x%p+p)%p; }
function prime(p) {
  if(p<2)return false;
  for(let t=2;t*t<=p;t++)if(p%t===0)return false;
  return true;
}
function projective(u,v,p,target=N) {
  if(!prime(p)||p<5||p>499)throw Error("prime must be between 5 and 499");
  const P=BigInt(p),a=Number((u**3n+v**3n)%P),b=Number((u+v)%P),n=Number((target%P+P)%P);
  let points=0,flexes=0;
  function check(x,y,z) {
    const F=a*x**3-y**3-b*x*z*z+y*z*z-n*z**3;
    if(mod(F,p)!==0)return;
    points++;
    const H=3*a*x*y*(b*x-y+3*n*z)-a*x*z*z+b*b*y*z*z;
    if(mod(H,p)===0)flexes++;
  }
  for(let x=0;x<p;x++)for(let y=0;y<p;y++)check(x,y,1);
  for(let y=0;y<p;y++)check(1,y,0);
  check(0,1,0);
  return {p,points,flexes,projectivePoints:p*p+p+1};
}
function first(u,v,cap=97) {
  for(let p=5;p<=cap;p++)if(prime(p)){
    const row=projective(u,v,p);
    if(row.flexes===0)return row;
  }
  return null;
}
function gcd(x,y){while(y)[x,y]=[y,x%y];return x;}

function ratioMap(u,v,N,at) {
 const A=u**3n+v**3n,B=u+v;
 const F=[[3,0,0,A],[0,3,0,-1n],[1,0,2,-B],[0,1,2,1n],[0,0,3,-N]];
 const H=[[2,1,0,-36n*A*B],[1,2,0,36n*A],[1,1,1,-108n*A*N],[1,0,2,12n*A],[0,1,2,-12n*B*B]];
 const zero=()=>Array.from({length:3},()=>[0n,0n,0n]);
 function pol(mons){
  const grad=[0n,0n,0n],hess=zero(),third=Array.from({length:3},zero);let val=0n;
  for(const [i,j,k,c] of mons){
   const power=[i,j,k]; const der=idx=>{let a=[...power],t=c;for(const v of idx){if(!a[v])return 0n;t*=BigInt(a[v]--);}return a.reduce((s,n,v)=>s*at[v]**BigInt(n),t);};
   val+=der([]);for(let r=0;r<3;r++){grad[r]+=der([r]);for(let s=0;s<3;s++){hess[r][s]+=der([r,s]);for(let t=0;t<3;t++)third[t][r][s]+=der([r,s,t]);}}
  }return {val,grad,hess,third};
 }
 const f=pol(F),h=pol(H);
 function mix(a,b){return a.map((row,i)=>row.map((_,j)=>{const x=(j+1)%3,y=(j+2)%3,r=(i+1)%3,s=(i+2)%3;return a[x][r]*b[y][s]+b[x][r]*a[y][s]-a[x][s]*b[y][r]-b[x][s]*a[y][r];}));}
 const form=(x,M,y)=>x.reduce((s,a,i)=>s+a*y.reduce((t,b,j)=>t+b*M[i][j],0n),0n),M=mix(f.hess,h.hess),theta=form(f.grad,M,h.grad);
 const dtheta=at.map((_,i)=>form(f.hess[i],M,h.grad)+form(f.grad,M,h.hess[i])+form(f.grad,mix(f.third[i],h.hess),h.grad)+form(f.grad,mix(f.hess,h.third[i]),h.grad));
 let J=0n;for(let i=0;i<3;i++)J+=f.grad[i]*(h.grad[(i+1)%3]*dtheta[(i+2)%3]-h.grad[(i+2)%3]*dtheta[(i+1)%3]);
 if(J%3n)throw Error('Jacobian normalization');J/=3n;
 const d=6n*h.val, c=A*A+A*B**3n-27n*A*A*N*N/4n;
 if(f.val===0n&&J*J!==theta**3n-3n*A*B*theta*d**4n+c*d**6n)throw Error('Jacobian point fails exact Weierstrass check '+[u,v,theta,J,d]);
 return {U:f.val,H:h.val,theta,J,d};
}
function oriented(u,v,N,generators,cap=199,checker=false){
 const A=u**3n+v**3n,B=u+v; if(N%2n)throw Error('even N required');
 const l=-3n*A*B,c=A*A+A*B**3n-27n*A*A*(N/2n)**2n,shift=9n*A*N/2n,disc=-16n*(4n*l**3n+27n*c*c);
 if(!disc||generators.length>8||cap>499||cap<5)throw Error('singular/oversized input');
 let classes=Array.from({length:3**generators.length},(_,i)=>i);const trace=[];let tested=0;
 for(let p=5;p<=cap;p++){
  let prime=true;for(let k=2;k*k<=p;k++)if(p%k===0){prime=false;break;}if(!prime)continue;
  const big=BigInt(p),red=x=>Number((x%big+big)%big),m=x=>(x%p+p)%p;
  if(!red(disc)||!red(A*B*N))continue;
  const a=red(l),b=red(c),iv=Array(p).fill(0);iv[1]=1;
  for(let j=2;j<p;j++)iv[j]=m(-Math.floor(p/j)*iv[p%j]);
  const O=-1,pts=[O],ys=Array.from({length:p},()=>[]),roots=new Int32Array(p).fill(-1);
  for(let y=0;y<p;y++){ys[y*y%p].push(y);roots[m(y*y%p*y-y)]=y;}
  for(let x=0;x<p;x++)for(const y of ys[m(x*x%p*x+a*x+b)])pts.push(x*p+y);
  if(pts.length%3)continue;
  const on=P=>P===O||m((P%p)**2-(Math.floor(P/p)**3+a*Math.floor(P/p)+b))===0;
  function add(P,Q){
   if(P===O)return Q;if(Q===O)return P;const x=Math.floor(P/p),y=P%p,z=Math.floor(Q/p),w=Q%p;
   if(x===z&&m(y+w)===0)return O;
   const t=x===z?m((3*x*x+a)*iv[m(2*y)]):m((w-y)*iv[m(z-x)]);
   const xx=m(t*t-x-z);return xx*p+m(t*(x-xx)-y);
  }
  const neg=P=>P===O?O:Math.floor(P/p)*p+m(-(P%p)),triple=new Set(pts.map(P=>add(P,add(P,P))));
  let Q=null;const aa=red(A),bb=red(B),nn=red(N);
  for(let x=0;x<p&&!Q;x++){const y=roots[m(aa*x**3-bb*x-nn)];if(y>=0)Q=[x,y,1];}
  if(!Q)for(let y=0;y<p;y++)if(m(aa-y**3)===0){Q=[1,y,0];break;}
  if(!Q)throw Error('no local projective point');
  const proj=ratioMap(u,v,N,Q.map(BigInt));if(red(proj.U)!==0)throw Error('local point off cubic');
  const den=red(proj.d);const s=!den?O:(red(proj.theta)*iv[den]**2%p)*p+red(proj.J)*iv[den]**3%p;
  if(!on(s))throw Error('oriented local class off curve');
  if(checker){const f=projective(u,v,p,N);if((f.flexes>0)!==triple.has(s))throw Error('oriented class contradicts independent flex census');}
  const G=generators.map(({x,y})=>{
   const X=x.map(BigInt),Y=y.map(BigInt);
   if(!red(X[1]))return O;
   if(!red(Y[1]))throw Error('inconsistent denominator');
   const P=(red(X[0])*iv[red(X[1])]%p)*p+m(red(Y[0])*iv[red(Y[1])]+red(shift));if(!on(P))throw Error('supplied Mordell-Weil reduction off curve');return P;
  });
  const before=classes.length;classes=classes.filter(i=>{let S=neg(s);for(const P of G){let t=i%3;i=Math.floor(i/3);if(t)S=add(S,t===1?P:add(P,P));}return triple.has(S);});tested++;
  if(classes.length<before)trace.push({p,order:pts.length,triples:triple.size,source:Q,image:s,generators:G,before,after:[...classes]});
  if(!classes.length)break;
 }
 return {u:String(u),v:String(v),N:String(N),cap,tested,classes,trace};
}
if(process.argv[2]==="--controls"){
  const rows=JSON.parse(readFileSync(new URL("rational-controls.json",import.meta.url),"utf8"));
  for(const row of rows){
    const u=BigInt(row.u),v=BigInt(row.v),A=u**3n+v**3n;
    const {U,theta,J,d}=ratioMap(u,v,210768n,row.P.map(BigInt));
    if(U!==0n||!d)throw Error("invalid rational source or missing affine point");
    const [xn,xd]=row.x.map(BigInt),[yn,yd]=row.y.map(BigInt);
    if(theta*xd!==xn*d*d||(J-9n*A*210768n*d**3n/2n)*yd!==yn*d**3n)throw Error("rational image mismatch");
  }
  console.log("exact rational controls: "+rows.length);
}else{
  const inrows=JSON.parse(readFileSync(process.argv[2]||new URL("oriented-input.json",import.meta.url),"utf8"));
  const out=inrows.map(r=>oriented(BigInt(r.u),BigInt(r.v),BigInt(r.N??210768),r.generators,r.cap??199,true));
  console.log(JSON.stringify(out,null,2));
}
