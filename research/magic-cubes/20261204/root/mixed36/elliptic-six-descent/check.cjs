"use strict";

const D=721n,E=35929n,N=D*E*(E-D),R=4n*N/216n;
const basisM=[342n,5208n,618n,11742n,12696n,15000n];
const U=[[32001982992n,1n],[2101512708n,1n],[17709835248n,1n],[932096592n,1n],[456028257636n,529n],[456028257636n,625n]];
const V=[[5724834737438880n,1n],[94454590173768n,1n],[2356718615792352n,1n],[21223839399840n,1n],[204055316218319832n,12167n],[84276758180678616n,15625n]];
const mod=(a,p)=>(a%p+p)%p;
function pow(a,n,p){let s=1;while(n){if(n%2)s=s*a%p;a=a*a%p;n=Math.floor(n/2);}return s;}
const red=(pair,p)=>mod(Number(pair[0]%BigInt(p))*pow(Number(pair[1]%BigInt(p)),p-2,p),p);
function add(P,Q,p){
  if(!P)return Q;if(!Q)return P;
  const [x,y]=P,[u,v]=Q;let slope;
  if(x===u){if(mod(y+v,p)===0)return null;slope=mod(3*x*x*pow(mod(2*y,p),p-2,p),p);}
  else slope=mod((v-y)*pow(mod(u-x,p),p-2,p),p);
  const z=mod(slope*slope-x-u,p);
  return [z,mod(slope*(x-z)-y,p)];
}
function multiple(k,P,p){let S=null;while(k){if(k%2)S=add(S,P,p);P=add(P,P,p);k=Math.floor(k/2);}return S;}
const pointKey=P=>P?P.join(","):"O";
function local79(){
  const p=79,H=[1,21],K=[0,19],coords=new Map(),labels=[[11,1],[9,0],[6,0],[1,1],[9,1],[10,1]];
  const constant=mod(Number((-432n*N*N)%79n),p);
  let all=1;for(let x=0;x<p;x++)for(let y=0;y<p;y++)if(mod(y*y-x*x*x-constant,p)===0)all++;
  for(let i=0;i<21;i++)for(let j=0;j<3;j++){const T=add(multiple(i,H,p),multiple(j,K,p),p);coords.set(pointKey(T),[i,j]);}
  if(coords.size!==63||all!==63||multiple(21,H,p)!==null||multiple(3,K,p)!==null)throw Error("group");
  const reduced=basisM.map((m,i)=>[red(U[i],p),red(V[i],p)]);
  for(let i=0;i<6;i++)if(String(coords.get(pointKey(reduced[i])))!==String(labels[i]))throw Error("point coordinates");
  const factors=[342n,5208n,N].map(m=>red([m,12n*N],p));
  const rows=[];
  for(let i=0;i<3;i++)for(let j=0;j<3;j++){
    let flags=0;
    for(let h=i;h<21;h+=3){
      const P=add(multiple(h,H,p),multiple(j,K,p),p);
      if(P===null||P[0]===0)flags|=7;else for(let t=0;t<3;t++)if(pow(P[0]*factors[t]%p,26,p)===1)flags|=1<<t;
    }rows.push([i,j,flags]);
  }
  return {prime:p,curveConstant:constant,H,K,groupOrder:all,labels,reduced,factors,rows};
}
function fieldProduct(A,B){
  const p=[0n,0n,0n,0n,0n];for(let i=0;i<3;i++)for(let j=0;j<3;j++)p[i+j]+=A[i]*B[j];
  return [p[0]+R*p[3],p[1]+R*p[4],p[2]];
}
function kummer(){
  const basis=U.map(([n,d])=>[n,0n,-108n*d]);
  return Array.from({length:64},(_,e)=>{
    let v=[1n,0n,0n];
    for(let j=0;j<6;j++)if(e&(1<<j))v=fieldProduct(v,basis[j]);
    return [e,...v.map(String)];
  });
}
function auxOrder(m,p,eta){
  const P=BigInt(p);
  if(mod(eta**3-Number(R%P),p)!==0||(6n*N*m)%P===0n)throw Error("bad prime");
  const k=red([12n*N,m],p), beta=mod(108*eta*eta,p),delta=mod(k-beta,p);
  const B=mod(-beta*k*k*mod(delta**3,p),p);
  const Q=[k*delta%p,k*delta*delta%p];
  if(!B||mod(Q[1]**2-Q[0]**3-B,p)!==0)throw Error("bad reduction");
  let T=Q,ord=1;while(T){T=add(T,Q,p);ord++;if(ord>2*p+4)throw Error("order bound");}
  return {p,eta,k,beta,delta,constant:B,point:Q,order:ord};
}

const report={field:"eta^3="+String(R),beta:"108*eta^2",basisM:basisM.map(String),
  mod79:local79(),kummerRepresentatives:kummer(),
  knownAuxiliaryOrders:{"342":[auxOrder(342n,11,10),auxOrder(342n,17,4)],
                        "5208":[auxOrder(5208n,5,2),auxOrder(5208n,23,2)]}};
console.log(JSON.stringify(report,null,2));
