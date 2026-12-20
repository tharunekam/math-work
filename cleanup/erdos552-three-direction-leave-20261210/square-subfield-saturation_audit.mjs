// Exact finite-field and graph regression for square-subfield saturation.
const audit=()=>{
 const assert=(x,m)=>{if(!x)throw Error(m||"assert")};
 let totals={fields:0,profiles:0,scaleChecks:0,labelChecks:0,orbitChecks:0,graphCases:0,vertices:0,wedges:0,sharpCases:0}, profiles=[];
 for(const [p,m] of [[3,1],[5,1],[7,1],[13,1],[19,1],[3,2],[5,2],[7,2],[13,2],[3,3]]){
  const s=p**m,Q=s*s,mod=x=>(x%p+p)%p;
  // Base field E using irreducible x^2-c for m=2, x^3-x-1 for p=3,m=3.
  const c=m===2?Array.from({length:p-1},(_,i)=>i+1).find(x=>!Array.from({length:p},(_,i)=>mod(i*i)).includes(x)):0;
  const ds=x=>Array.from({length:m},(_,i)=>Math.floor(x/p**i)%p),enc=a=>a.reduce((z,x,i)=>z+mod(x)*p**i,0);
  const ea=(a,b)=>enc(ds(a).map((x,i)=>x+ds(b)[i])),en=a=>enc(ds(a).map(x=>-x)),em=(a,b)=>{let A=ds(a),B=ds(b),v=Array(2*m-1).fill(0);for(let i=0;i<m;i++)for(let j=0;j<m;j++)v[i+j]+=A[i]*B[j];for(let i=v.length-1;i>=m;i--){if(m===2)v[i-2]+=c*v[i];else if(m===3){v[i-3]+=v[i];v[i-2]+=v[i]}}return enc(v.slice(0,m))};
  const esq=new Set();for(let a=1;a<s;a++)esq.add(em(a,a));assert(esq.size===(s-1)/2,"base squares");
  const C=Array.from({length:s-1},(_,i)=>i+1).find(x=>!esq.has(x));
  const fa=(a,b)=>ea(a%s,b%s)+s*ea(Math.floor(a/s),Math.floor(b/s)),fn=a=>en(a%s)+s*en(Math.floor(a/s)),fm=(a,b)=>{let A=a%s,B=Math.floor(a/s),D=b%s,F=Math.floor(b/s);return ea(em(A,D),em(C,em(B,F)))+s*ea(em(A,F),em(B,D))};
  let sq=new Set();for(let a=1;a<Q;a++)sq.add(fm(a,a));assert(sq.size===(Q-1)/2,"extension squares");for(let a=1;a<s;a++)assert(sq.has(a),"base in squares");
  const alpha=Array.from({length:Q-1},(_,i)=>i+1).find(x=>!sq.has(x)),chi=a=>a===0?0:sq.has(a)?1:-1;
  const w=Array.from({length:s-1},(_,i)=>i+1).find(x=>ea(ea(em(x,x),en(x)),1)===0);let fw=w;if(!fw)fw=Array.from({length:Q-1},(_,i)=>i+1).find(x=>fa(fa(fm(x,x),fn(x)),1)===0);assert(fw,"root");
  assert(Array.from({length:s},(_,a)=>chi(s+a)).reduce((a,b)=>a+b,0)===-1,"line sum");
  totals.fields++;
  for(let d=0;d<=m;d++){
   const u=p**d, H=Array.from({length:s*u},(_,i)=>i), h=H.length;let A=H.reduce((z,x)=>z+chi(x),0);assert(A===s-u,"character sum");let stable=H.every(x=>fm(fw,x)<h);if(!stable)continue;
   let caps=[];for(const scale of [1,alpha]){let bad=new Set(H.map(x=>fm(x,scale))),seen=new Set(),pairs=[];for(let a=1;a<Q;a++)if(!seen.has(a)){let cyc=[],x=a;do{cyc.push(x);seen.add(x);x=fm(x,fw)}while(x!==a);assert(cyc.length===2||cyc.length===6,"cycle");let good=cyc.map(b=>!bad.has(fn(fm(b,b))));assert(good.every(g=>g===good[0]),"uniform cycle");if(good[0])for(let i=0;i<cyc.length;i+=2)pairs.push([cyc[i],cyc[i+1]]);totals.orbitChecks++;totals.labelChecks+=cyc.length}
   let expected=Q-h-chi(scale)*A;assert(2*pairs.length===expected,"capacity");caps.push({scale,pairs});totals.scaleChecks++}
   let K=(s+1)*(s-u);assert(2*caps[1].pairs.length===K,"optimal scale");assert(h*(s+1)===s*(s+1)+(Q-1-K)*s,"spectral equality");totals.profiles++;if(K>=2)totals.sharpCases++;
   profiles.push({p,m,s,Q,d,u,h,K});
   if(Q<=625&&K>=4){const k=Math.min(K,6),pairs=caps[1].pairs.slice(0,k/2),B=pairs.flat(),Dall=new Set(H.map(x=>fm(x,alpha)));for(let r of new Set([1,Math.min(8,h),Math.min(9,h),h])){
    let D=new Set();if(r%2)D.add(0);for(let x of Dall)if(x!==0&&D.size<r&&!D.has(x)){D.add(x);D.add(fn(x))}assert(D.size===r);
    const labels=[0,...B],nV=labels.length*Q,adj=Array.from({length:nV},()=>new Set()),live=v=>!(v<Q&&D.has(v)),idx=new Map(labels.map((x,i)=>[x,i])),v=(b,x)=>idx.get(b)*Q+x;
    const edge=(a,b,ins)=>{assert(a!==b&&live(a)&&live(b)&&adj[a].has(b)!==ins&&adj[b].has(a)!==ins,"edge");if(ins){adj[a].add(b);adj[b].add(a)}else{adj[a].delete(b);adj[b].delete(a)}};
    for(let i=0;i<labels.length;i++)for(let j=i+1;j<labels.length;j++)for(let x=0;x<Q;x++){let a=i*Q+x,b=j*Q+fa(fm(labels[i],labels[j]),fn(x));if(live(a)&&live(b))edge(a,b,true)}
    for(let b of B)for(let x of D)edge(v(b,fn(x)),v(b,fa(fm(b,b),x)),true);
    for(let [b,c] of pairs)for(let x of D)edge(v(b,fa(fm(b,b),x)),v(c,fa(fm(c,c),fn(x))),false);
    const wedges=new Set();for(let i=0;i<nV;i++)if(live(i)){assert(adj[i].size===k,"degree");totals.vertices++;const a=[...adj[i]].sort((a,b)=>a-b);for(let j=0;j<k;j++)for(let l=j+1;l<k;l++){let key=a[j]*nV+a[l];assert(!wedges.has(key),"C4");wedges.add(key);totals.wedges++}}totals.graphCases++;
   }}
  }
 }
 return {totals,profiles};
};
console.log(JSON.stringify(audit(),null,2));
