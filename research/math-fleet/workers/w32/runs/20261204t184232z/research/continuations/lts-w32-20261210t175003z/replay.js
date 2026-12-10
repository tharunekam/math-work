function replay(W,C){
 const g=(a,b)=>b===0n?(a<0n?-a:a):g(b,a%b),mul=([a,b],[c,d])=>[a*c-b*d,a*d+b*c],conj=([a,b])=>[a,-b],norm=([a,b])=>a*a+b*b,add=([a,b],[c,d])=>[a+c,b+d],sub=([a,b],[c,d])=>[a-c,b-d],sc=(a,z)=>z.map(t=>t*a),det=([a,b],[c,d])=>a*d-b*c,cv=z=>z.map(BigInt),key=z=>z.join(","),eq=(a,b)=>key(a)===key(b),assert=(b,msg)=>{if(!b)throw Error(msg)},div=(z,w)=>{let n=norm(w),v=mul(z,conj(w));assert(v.every(t=>t%n===0n),"nonintegral quotient");return v.map(t=>t/n)},factor=(ds,h)=>ds.reduce((v,d,j)=>{for(let k=0;k<h[j];k++)v=mul(v,d);for(let k=h[j];k<2;k++)v=mul(v,conj(d));return v},[1n,0n]);
 const lab=([a,b],[c,d])=>a*a+b*b+c*c+d*d+2n*(a*c+b*d);
 const uniq=(a,b)=>{assert(new Set(a.map(key)).size===a.length,"A not set");assert(new Set(b.map(key)).size===b.length,"B not set");let s=new Set(a.map(key));assert(b.every(v=>!s.has(key(sc(-1n,v)))),"colors intersect")};
 const stats=(a,b)=>{uniq(a,b);let s=new Set(),d=0n;for(let x of a)for(let y of b){let l=lab(x,y);s.add(l);d=g(d,l)}return {K:s.size,gcd:String(d),edges:a.length*b.length}};
 let out={weighted:[],cross:[],edges:0,primeChecks:0,witnesses:0,secondPinTests:0,secondPinShares:0,largeQWitnesses:0};
 for(let c of W.results){
  let ds=W.deltas.slice(0,c.r).map(cv),ps=ds.map(norm),bs=W.base.map(cv),A=c.A.flatMap(({h,bs:inds})=>inds.map(i=>({h,i,z:mul(factor(ds,h),bs[i])}))),B=c.B.flatMap(({h,bs:inds})=>inds.map(i=>({h,i,z:mul(factor(ds,h),bs[i])})));
  let s=stats(A.map(x=>x.z),B.map(x=>x.z));assert(s.K===c.K&&s.gcd===c.gcd,"weighted stats mismatch");let cats=new Map(),fg=new Map(),weights=new Map();
  for(let a of A)for(let b of B){let d=a.h.map((v,j)=>v-b.h[j]),abs=d.map(Math.abs),k=key(abs),L=lab(a.z,b.z);if(cats.has(L))assert(cats.get(L)===k,"mixed category");cats.set(L,k);
   for(let j=0;j<ds.length;j++){let p=ps[j],v=L,ord=0;while(v%p===0n&&v!==0n){ord++;v/=p}assert(abs[j]===0?ord>=2:ord===2-abs[j],"valuation");out.primeChecks++}
   let f=a.i+","+b.i;if(!fg.has(f))fg.set(f,new Map());let m=fg.get(f),old=m.get(L);if(old)assert(eq(old,d)||(eq(old,d.map(x=>-x))&&det(bs[a.i],bs[b.i])===0n),"signed collision");else m.set(L,d);
  }
  for(let a of c.A)for(let b of c.B){let k=key(a.h.map((x,j)=>Math.abs(x-b.h[j])));weights.set(k,Math.max(weights.get(k)||0,Math.min(a.bs.length,b.bs.length)))}
  assert(new Set(cats.values()).size===c.categoryCount,"category count");for(let [k,v] of c.fixedPairCardinalities)assert(fg.get(k).size===v,"fixed pair count");
  let wt=[...weights.values()].reduce((a,b)=>a+b,0);assert(wt===c.weighted,"weighted mass");out.edges+=s.edges;out.weighted.push({kind:c.kind,r:c.r,...s,weighted:wt});
 }
 for(let c of C.cases){
  let ds=c.alpha.map(cv),beta=cv(c.beta),T=BigInt(c.T),q=BigInt(c.q),Q=BigInt(c.Q),W=BigInt(c.W),dd=[...ds,beta],bases=c.Acore.map(cv);
  let ac=c.hlist.flatMap((h,j)=>bases.map((a,i)=>({j,i,a,z:mul(factor(dd,h),a)}))),A=[...ac.map(x=>x.z),factor(dd,c.extraA)],X=bases.reduce((x,a)=>norm(a)>x?norm(a):x,0n);
  let f0=factor(dd,c.k0),f1=factor(dd,c.k1),extra=factor(dd,c.extraB),res={r:c.r,separated:c.separated};
  for(let [name,pairs] of [["optimized",c.pairs],["control",c.controlPairs]]){
   let b0=pairs.map(p=>mul(f0,cv(p.b))),b1=pairs.map(p=>mul(f1,cv(p.bp))),B=[...b0,...b1,extra],s=stats(A,B);assert(s.K===c[name].K&&s.gcd==="1","cross stats mismatch");let core=stats(ac.map(x=>x.z),[...b0,...b1]);assert(core.K===c[name].coreK&&core.gcd===String(W),"core stats");out.edges+=s.edges;res[name]=s;
   let witnesses=0;
   for(let i=0;i<pairs.length;i++){let [j,k]=c.pairOrder[i],pin=ac.find(a=>a.j===j&&a.i===k),b=cv(pairs[i].b),bp=cv(pairs[i].bp);
    if(lab(pin.z,b0[i])!==lab(pin.z,b1[i]))continue;
    if(norm(b)===norm(bp))continue;
    witnesses++;
    if(name!=="optimized")continue;
    let u=div(pin.z,[q,0n]),z=div(sub(sc(Q,b),u),beta),w=add(sc(2n,u),sc(q,z));assert(eq(sc(Q,bp),add(u,mul(conj(beta),z))),"half-angle parametrization");
    let large=q>2n*Q*Q*X;
    if(large)out.largeQWitnesses++;
    for(let other of ac){let v=div(other.z,[q,0n]),d=det(sub(v,u),w),dif=lab(other.z,b0[i])-lab(other.z,b1[i]);assert(dif===4n*q*T*d,"norm difference formula");out.secondPinTests++;
      if(d===0n){assert(other.j===j,"cross-copy shared pair");if(other!==pin){out.secondPinShares++;assert(!large,"large q second pin");let Ubar=ds.reduce((v,a,l)=>mul(v,c.hlist[j][l]===2?conj(a):a),[1n,0n]);div(sub(other.a,pin.a),Ubar)}}
    }
   }assert(witnesses===c[name].witnesses,"witness count");if(name==="optimized")out.witnesses+=witnesses;
  }out.cross.push(res);
 }
 return out;
}
const fs=require('node:fs');console.log(JSON.stringify(replay(JSON.parse(fs.readFileSync('weighted-masks.json','utf8')),JSON.parse(fs.readFileSync('cross-sign.json','utf8'))),null,2));
