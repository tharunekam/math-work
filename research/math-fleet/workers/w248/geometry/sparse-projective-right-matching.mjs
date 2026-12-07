function sparseRightMatch(p,u,A,roundLimit=1) {
 const mod=x=>(x%p+p)%p,inv=new Int32Array(p),squares=new Uint8Array(p);inv[1]=1;
 for(let j=2;j<p;j++)inv[j]=mod(-Math.floor(p/j)*inv[p%j]);
 for(let j=1;j<p;j++)squares[j*j%p]=1;
 const vec=x=>x===p?[1,0]:[x,1],det=(x,y)=>mod(x[0]*y[1]-x[1]*y[0]);
 const frame=(x,y,z)=>{const a=det(z,y),b=det(x,z);return [a*x[0]%p,b*y[0]%p,a*x[1]%p,b*y[1]%p];};
 const adj=([a,b,c,d])=>[d,-b,-c,a],mul=([a,b,c,d],[x,y,z,t])=>[mod(a*x+b*z),mod(a*y+b*t),mod(c*x+d*z),mod(c*y+d*t)];
 const active=new Uint8Array(p+1);for(const t of A)active[t]=1;
 const split=i=>{const j=i%p,z=(i-j)/p,q=z%p;return [(z-q)/p,q,j];};
 const enc=(l,q,j)=>(l*p+q)*p+j,cycle=i=>Math.floor(i/p);
 function matrix([a,b,c,d]){
  if(!squares[mod(a*d-b*c)])return -1;
  if(!c)return enc(p,d*inv[a]%p,b*inv[a]%p);
  const r=inv[c],l=a*r%p,j=d*r%p,q=mod(b*r-l*j);return enc(l,q,j);
 }
 function rotate(i){
  const [l,q,j]=split(i);
  if(l===p)return enc(j*inv[q]%p,mod(-inv[q]),0);
  if(j===0)return enc(p,mod(-inv[q]),mod(-l*inv[q]));
  const v=inv[j];return enc(mod(l+q*v),q*v%p*v%p,mod(-v));
 }
 function translate(i,step){const j=i%p;return i-j+mod(j+step);}
 function value(i){const [l,q,j]=split(i);if(l===p)return (u+j)*inv[q]%p;
  const h=(u+j)%p;return h?mod(l+q*inv[h]):p;}
 function sites(c){
  const q=c%p,l=(c-q)/p,res=[];
  for(const v of A){if(v===l)continue;
   const j=l===p?mod(q*v-u):v===p?mod(-u):mod(q*inv[mod(v-l)]-u);
   res.push(c*p+j);
  }
  return res;
 }
 function transEdges(i){return [translate(i,-1),translate(i,1)].filter(x=>!active[value(x)]);}
 function numberMatched(V,edges){
  const held=new Map;
  function aug(i,searched){for(const y of edges(i)){if(searched.has(y))continue;searched.add(y);const old=held.get(y);
   if(old===undefined||aug(old,searched)){held.set(y,i);return true;}}
   return false;
  }
  let matched=0;for(const i of V)if(aug(i,new Set))matched++;return matched;
 }
 if(p<5||2*A.length>p+1)return {pass:false,volume:2*A.length>p+1};
 const candidates=new Set,left=[2,3].map(step=>adj(frame(vec(u),vec(mod(u+1)),vec(mod(u+step)))));
 const V=A.map(vec);
 for(let a=0;a<V.length;a++)for(let b=0;b<V.length;b++)if(b!==a)for(let c=0;c<V.length;c++)if(c!==a&&c!==b){
  const M=frame(V[a],V[b],V[c]);for(const R of left){const i=matrix(mul(M,R));if(i>=0)candidates.add(cycle(i));}
 }
 const deficient=new Set;let lost=0;
 for(const c of candidates){const S=sites(c),m=numberMatched(S,transEdges);
  if(m<S.length){lost+=S.length-m;deficient.add(c);}
 }
 if(!lost)return {pass:true,round:0,candidates:candidates.size,deficient:0,lost};
 const used=new Set(deficient);
 for(let round=0;round<=roundLimit;round++){
  const V=[],E=new Map,next=new Set;
  for(const c of used)for(const i of sites(c)){
   V.push(i);const dest=transEdges(i),z=rotate(i);
   if(!active[value(z)]){
    const d=cycle(z);
    if(used.has(d)||!active[value(translate(z,1))]&&!active[value(translate(z,-1))])dest.push(z);
    else next.add(d);
   }
   E.set(i,dest);
  }
  const m=numberMatched(V,i=>E.get(i));
  if(m===V.length)return {pass:true,round,candidates:candidates.size,deficient:deficient.size,lost,cycles:used.size,sources:V.length};
  if(round===roundLimit||next.size===0)return {pass:false,closed:next.size===0,round,candidates:candidates.size,deficient:deficient.size,lost,cycles:used.size,sources:V.length,unmatched:V.length-m};
  for(const c of next)used.add(c);
 }
}
export {sparseRightMatch};
