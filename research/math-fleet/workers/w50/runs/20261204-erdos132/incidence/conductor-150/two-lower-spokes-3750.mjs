function mirror3750(p){
 const mod=(a,n)=>(a%n+n)%n,L=125,B=30;for(let d=2;d*d<=p;d++)if(p%d===0)throw Error('composite');
 function pow(a,n){let b=1;for(;n;n=Math.floor(n/2),a=a*a%p)if(n%2)b=b*a%p;return b;}
 let root;for(let a=2;!root;a++){const z=pow(a,(p-1)/30);if([2,3,5].every(k=>pow(z,30/k)!==1))root=z;}
 const phase=Array.from({length:30},(_,k)=>pow(root,k));
 function put(M,e,x,y){const i=mod(e,L),q=(e-i)/L,a=phase[mod(6*q,30)],b=phase[mod(-6*q,30)],old=M.get(i)||[0,0],v=mod(old[0]+x*a,p),w=mod(old[1]+y*b,p);if(v||w)M.set(i,[v,w]);else M.delete(i);}
 function mon(i,h=0){const r=new Map();put(r,i,phase[mod(h,30)],phase[mod(-h,30)]);return r;}
 function add(a,b,sg=1){const r=new Map(a);for(const[i,[v,w]] of b)put(r,i,sg*v,sg*w);return r;}
 function mul(a,b){const r=new Map();for(const[i,[v,w]]of a)for(const[j,[x,y]]of b)put(r,i+j,v*x,w*y);return r;}
 function cn(a){const r=new Map();for(const[i,[v,w]]of a)put(r,-i,w,v);return r;}
 function rec(a){const A=[...a].filter(([,v])=>v[0]),B=[...cn(a)].filter(([,v])=>v[0]);if(!A.length||!B.length)return true;if(A.length!==B.length)return false;
  const [i,[x]]=A[0];for(const[j]of B){const s=i-j,T=new Map();for(const[k,[v,w]]of B)put(T,k+s,v,w);const h=T.get(i)?.[0];if(h&&A.every(([e,[z]])=>{const y=T.get(e)?.[0];return y&&(z*h-x*y)%p===0;}))return true;}return false;}
 const one=mon(0),O=new Map(),total=[];for(let d=0;d<6;d++){
  const R=mon(1,5*d),E=add(R,mul(R,R),-1),pre=[];
  for(let v=0;v<6;v++)for(let j=0;j<625;j++){const Y=add(E,mon(j,5*v)),P=add(Y,one,-1),rY=rec(Y),rP=rec(P);if(!rY&&!rP&&!rec(mul(Y,cn(P))))continue;pre.push({j,v,Y,bank:[...(!rY?[Y]:[]),...(!rP?[P]:[])]});}
  const rows=[];for(let k=0;k<6;k++)for(let l=0;l<25;l++){if(!k&&!l)continue;const C=mon(25*l,5*k),W=add(E,C,-1),bar=cn(W),hits=[];
   for(const {j,v,Y,bank} of pre){
     if(!bank.every(w=>rec(mul(w,bar))))continue;
     const P=add(Y,C,-1);if(!rec(P)&&!rec(mul(P,bar)))continue;hits.push([j,v]);}
   rows.push({k,l,hits});
  }total.push({d,pre:pre.length,rows});
 }return {p,primitive30:root,total};
}
const r=mirror3750(Number(process.argv[2]||60601));
for(const rec of r.total){if(rec.rows.length!==149)throw Error('missing lower spoke');const wanted=[[1,(rec.d+3)%6],[2,(2*rec.d)%6]];for(const row of rec.rows){if(row.hits.length!==2||row.hits.some(h=>!wanted.some(w=>h[0]===w[0]&&h[1]===w[1])))throw Error('unexpected continuation');}}
console.log(JSON.stringify(r));
