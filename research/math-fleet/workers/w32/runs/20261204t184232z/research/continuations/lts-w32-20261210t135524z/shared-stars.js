const cases=(function generate(){
 const mod=(a,p)=>(a%p+p)%p, add=(a,b)=>[a[0]+b[0],a[1]+b[1]], sub=(a,b)=>[a[0]-b[0],a[1]-b[1]], mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]], norm=a=>a[0]*a[0]+a[1]*a[1];
 const gcd=(a,b)=>b===0n?(a<0n?-a:a):gcd(b,a%b);
 function pow(a,n,p){let x=1n;a=mod(a,p);while(n){if(n&1n)x=x*a%p;a=a*a%p;n>>=1n}return x}
 const inv=(a,p)=>pow(a,p-2n,p);
 function root(p){for(let i=2n;i<p;i++)if(pow(i,(p-1n)/2n,p)===p-1n)return pow(i,(p-1n)/4n,p);throw Error("no root")}
 function prime(p){if(p<2n)return false;for(let d=2n;d*d<=p;d++)if(p%d===0n)return false;return true}
 const blocks=[5n,101n,1001n].map(x=>{const a=[];for(let p=x;a.length<4;p+=4n)if(prime(p))a.push(p);return a});
 function crt(values,ps){let a=0n,M=1n;for(let j=0;j<ps.length;j++){const p=ps[j];a+=M*mod((values[j]-a)*inv(M,p),p);M*=p}return a>M/2n?a-M:a}
 function check(x,s){if(!x)throw Error(s)}
 function run(b){
  const ps=blocks.slice(0,b).flat(),Q=ps.reduce((x,y)=>x*y,1n),r=41n,M=Q*r,all=ps.concat(r),io=ps.map(root);
  const n=2**b;
  const word=(h,k)=>Array.from({length:b},(_,j)=>k+((h>>j)&1));
  const local=(w,j)=>w[Math.floor(j/4)]===j%4?[-2n,1n]:[0n,-1n];
  function point(pairs,rr=[0n,0n]){
   const x=pairs.map(([a,c],j)=>mod((a+c)*inv(2n,ps[j]),ps[j]));
   const y=pairs.map(([a,c],j)=>mod((c-a)*inv(2n*io[j],ps[j]),ps[j]));
   return [crt(x.concat(rr[0]),all),crt(y.concat(rr[1]),all)];
  }
  function factors(offset){
   return Array.from({length:b},(_,j)=>{
    const v=ps.map((p,k)=>k===4*j+offset?-inv(io[k],p):k===4*j+offset+1?inv(io[k],p):0n);
    let t=crt(v.concat(0n),all);if(t%2n)t+=M;return t;
   });
  }
  function products(ts){
   return Array.from({length:n},(_,h)=>ts.reduce((u,t,j)=>mul(u,[1n,((h>>j)&1)?-t:t]),[1n,0n]));
  }
  const T=factors(0),S=factors(2),H=products(T),J=products(S);
  let g=crt(ps.map(()=>-1n).concat(mod(2n*Q,r)),all);if(g%2n===0n)g+=M;
  const G=[g,0n];
  const C=point(ps.map((_,j)=>j%4<2?[0n,1n]:[1n,0n]),[mod(-g,r),0n]);
  const words=[],fact=[],generic=[],control=[],witness=[];
  for(let h=0;h<n;h++){
   const w=word(h,0),idx=words.length;
   let v=point(ps.map((_,j)=>local(w,j)));if(h%2)v=add(v,[M,0n]);
   const f=add(mul(G,H[h]),C);
   words.push(w);fact.push(f);generic.push(v);control.push(v);
   for(let k=0;k<n;k++){
    const u=word(k,2),z=mul(G,mul(H[h],J[k]));
    words.push(u);fact.push(sub(sub(z,f),[2n*Q,0n]));generic.push(sub(sub(z,v),[2n*Q,0n]));
    control.push(add(point(ps.map((_,j)=>local(u,j))),[BigInt(h)*M,0n]));
   }
   witness.push({pin:idx,targets:Array.from({length:n},(_,i)=>idx+i+1)});
  }
  const L=norm(mul(G,mul(H[0],J[0])));
  function stats(base){
   const A=base.map(v=>add(v,[Q,0n]));
   const keys=new Set(A.map(v=>v.join(",")));
   check(keys.size===A.length&&A.every(v=>!keys.has(v.map(x=>-x).join(","))),"disjoint");
   let K=new Map(),pinCount=0,edges=0,deficit=0,maxFiber=0,div=0n,X=0n;
   const cat=[new Set(),new Set(),new Set()];
   for(let i=0;i<A.length;i++){
    const a=A[i];if(norm(a)>X)X=norm(a);let pin=new Map();
    for(let j=0;j<A.length;j++){
     const d=norm(add(a,A[j]));check(d>0n,"zero");K.set(d,(K.get(d)||0)+1);pin.set(d,(pin.get(d)||0)+1);div=gcd(div,d);
     const k=Number(i%(n+1)!==0)+Number(j%(n+1)!==0);cat[k].add(d);
    }
    deficit+=A.length-pin.size;for(const v of pin.values())maxFiber=Math.max(maxFiber,v);
    if(pin.has(L)){pinCount++;edges+=pin.get(L)}
   }
   return {n:A.length,K:K.size,gcd:div,maxFiber,deficit,pinCount,edges,sharedMultiplicity:K.get(L)||0,categoryK:cat.map(x=>x.size),X,subperiod:X<M*M};
  }
  for(const A of [fact,generic,control]){
   for(let i=0;i<A.length;i++){
    check(A[i].every(x=>x%r===0n),"r");
    for(let j=0;j<ps.length;j++){
     const p=ps[j],v=A[i],l=local(words[i],j);
     check(mod(v[0]-io[j]*v[1],p)===mod(l[0],p)&&mod(v[0]+io[j]*v[1],p)===mod(l[1],p),"point residue");
    }
   }
  }
  for(const A of [fact,generic])for(const w of witness)for(const i of w.targets)check(norm(add(add(A[w.pin],A[i]),[2n*Q,0n]))===L,"shared label");
  return {b,ps,Q,r,M,io,T,S,H,J,g,C,words,fact,generic,control,witness,L,stats:{fact:stats(fact),generic:stats(generic),control:stats(control)}};
 }
 return [1,2,3].map(run);
})();
console.log(JSON.stringify(cases,(_,v)=>typeof v==='bigint'?v.toString():v,2));
