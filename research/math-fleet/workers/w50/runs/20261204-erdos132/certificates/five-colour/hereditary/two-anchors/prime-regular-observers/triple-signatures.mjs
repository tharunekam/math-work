export function prime(n){if(n<2)return false;for(let d=2;d*d<=n;d++)if(n%d===0)return false;return true;}
export function field(m,p){
 if(!prime(p)||p<=3||(p-1)%m)throw Error("bad split prime");
 const fp=x=>(x%p+p)%p,inv=new Int32Array(p);inv[1]=1;for(let a=2;a<p;a++)inv[a]=p-(Math.floor(p/a)*inv[p%a])%p;
 for(let u=2;u<p;u++){
  const X=[1];let t=u;for(let j=1;j<m&&t!==1;j++){X.push(t);t=t*u%p;}
  if(X.length!==m||t!==1)continue;
  const Y=X.map((a,i)=>X[(m-i)%m]),C=X.map((x,i)=>fp(2-x-Y[i])),label=new Int32Array(p).fill(-1);
  for(let k=1;k<=Math.floor(m/2);k++){if(label[C[k]]!==-1||!C[k])throw Error("old chord collision");label[C[k]]=k;}
  return {m,p,u,X,Y,C,label,fp,inv};
 }throw Error("split root missing");
}
export function signatures(f){
 const {m,p,u,X,Y,C,label,fp,inv}=f,h=m>>1,keys=new Set;let sat=0,tri=0;
 for(let a=1;a<=h;a++)for(let x=0;x<p;x++){
  if(x===1)continue;const y=fp(1+C[a]*inv[fp(x-1)]);
  if((x===0&&y===0)||x*y%p===1)continue;
  const hit=[];
  for(let i=1;i<m;i++){const b=label[fp((x-X[i])*(y-Y[i]))];if(b>=0)hit.push([i,b]);}
  sat++;if(hit.length<2)continue;
  for(let c1=0;c1<hit.length;c1++)for(let c2=c1+1;c2<hit.length;c2++){const [i,b]=hit[c1],[j,c]=hit[c2];keys.add(((((i*m+j)*m+a)*m+b)*m+c));tri++;}
 }
 return {sat,tri,keys};
}
export function unpack(m,key){const v=[];for(let k=0;k<5;k++){v.unshift(key%m);key=Math.floor(key/m);}if(key)throw Error("signature overflow");return v;}
export function passes(f,key){
 const {m,p,X,Y,C,fp,inv}=f,[i,j,a,b,c]=unpack(m,key);
 const A=1-Y[i],B=1-X[i],D=1-Y[j],E=1-X[j],s=C[b]-C[a],t=C[c]-C[a];
 const det=fp(A*E-B*D);if(!det)throw Error("three distinct roots collinear on good split conic");
 const x=fp((s*E-B*t)*inv[det]),y=fp((A*t-s*D)*inv[det]);
 return !(x===0&&y===0)&&x*y%p!==1&&fp((x-1)*(y-1))===C[a];
}
export function cover(m,max=24){
 if(m**5>Number.MAX_SAFE_INTEGER)throw Error("signature keys exceed the exact representation");
 let live,records=[];
 for(let l=1;records.length<max;l++){const p=l*m+1;if(!prime(p)||p<5)continue;const f=field(m,p);
  let sat=0,tri=0;
  if(!live){const r=signatures(f);sat=r.sat;tri=r.tri;live=[...r.keys].sort((a,b)=>a-b);}
  else live=live.filter(key=>passes(f,key));
  records.push({p,u:f.u,remaining:live.length,...(sat?{observers:sat,rooted_triples:tri}:{})});
  if(!live.length)break;
 }
 return {m,records,remaining:live.slice(0,10).map(x=>unpack(m,x)),total:live.length};
}
