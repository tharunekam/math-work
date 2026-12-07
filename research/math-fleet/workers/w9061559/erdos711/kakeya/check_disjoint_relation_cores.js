function audit(){
 let configurations=0,blocks=0,survivors=0,relations=0,eliminations=0,integerRelations=0,primeRelations=0,multiBlock=0,deficient=0,maxBlocks=0,maxSupport=0,seed=711;
 const rng=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 function check(D,k,starts,q){
  const mod=x=>q?((x%q)+q)%q:x;
  const P=new Map(D.map((d,i)=>[d,Array.from({length:k},(_,j)=>mod(starts[i]+j*d))]));
  if([...P.values()].some(r=>new Set(r).size!==k))return;
  const s=new Set([...P.values()].flat()).size,m=D.length;
  if(!m)return;
  const a=Math.max(3,Math.ceil(Math.sqrt(k)));let t=1;while(a*(a-1)**(t-1)<=m)t++;
  const C=Math.floor(s/(k-a+1)), L=Math.floor(m/(2*C));
  if(C<1)throw Error("capacity");
  const cores=[],certs=[];let remaining=D.slice();
  for(let l=0;l<L;l++){
   const B=[],W=new Map(),adj=new Map(),link=(u,v)=>{if(!adj.has(u))adj.set(u,[]);if(!adj.has(v))adj.set(v,[]);adj.get(u).push(v);adj.get(v).push(u)};
   const site=x=>"s:"+x,row=d=>"r:"+d,val=x=>Number(x.slice(2));
   function path(u,v){const prev=new Map([[u,null]]),dep=new Map([[u,0]]),Q=[u];for(let i=0;i<Q.length;i++){const x=Q[i];if(x===v){let out=[];for(let z=x;z!==null;z=prev.get(z))out.push(z);return out.reverse()}if(dep.get(x)>=4*t-2)continue;for(const y of adj.get(x)||[])if(!prev.has(y)){prev.set(y,x);dep.set(y,dep.get(x)+1);Q.push(y)}}return null}
   for(const d of remaining){
    let R=P.get(d),path0=null;
    for(let i=0;i<k&&!path0;i++)for(let j=i+1;j<k&&!path0;j++)path0=path(site(R[i]),site(R[j]));
    if(!path0){B.push(d);for(const x of R)link(row(d),site(x));continue}
    let cyc=[...path0,row(d),path0[0]],h=new Map();
    for(let i=1;i<cyc.length;i+=2){const e=val(cyc[i]),r=P.get(e),c=r.indexOf(val(cyc[i+1]))-r.indexOf(val(cyc[i-1]));if(!c||Math.abs(c)>=k||h.has(e))throw Error("cycle coefficients");h.set(e,c)}
    if(h.size<2||h.size>2*t||!h.has(d)||[...h.keys()].some(e=>e!==d&&!B.includes(e)))throw Error("support");
    W.set(d,h);
   }
   if(B.length>C)throw Error("core bound");
   const Bset=new Set(B);remaining=remaining.filter(d=>!Bset.has(d));cores.push(Bset);certs.push(W);blocks++;
  }
  if(remaining.length*2<m)throw Error("survivors");
  if(s<m)deficient++;
  if(L>=2)multiBlock++;
  maxBlocks=Math.max(maxBlocks,L);configurations++;survivors+=remaining.length;
  const prime=x=>x>1&&Array.from({length:Math.floor(Math.sqrt(x))-1},(_,i)=>i+2).every(p=>x%p);
  for(const d of remaining){
   const witnesses=certs.map(w=>w.get(d));
   for(let l=0;l<L;l++){
    const h=witnesses[l];
    if(!h||[...h.keys()].some(e=>e!==d&&!cores[l].has(e)))throw Error("witness");
    const sum=[...h].reduce((v,[e,c])=>v+e*c,0);
    if(mod(sum)!==0)throw Error("relation");
    if(!q||q>2*t*(k-1)*Math.max(...D)){if(sum!==0)throw Error("integer");integerRelations++;if(D.every(e=>e>k-1&&prime(e))){if(h.size<3)throw Error("prime support");primeRelations++}}
    relations++;maxSupport=Math.max(maxSupport,h.size);
   }
   for(let l=1;l<L;l++){
    const h0=witnesses[0],h=witnesses[l],v=new Map();
    for(const [e,c] of h)v.set(e,(v.get(e)||0)+h0.get(d)*c);
    for(const [e,c] of h0)v.set(e,(v.get(e)||0)-h.get(d)*c);
    if(v.get(d)!==0)throw Error("pivot elimination");v.delete(d);
    if([...v.values()].some(c=>!c||Math.abs(c)>(k-1)**2)||![...v.keys()].some(e=>cores[l].has(e)))throw Error("elimination support");
    if(mod([...v].reduce((z,[e,c])=>z+e*c,0))!==0)throw Error("elimination");eliminations++;
   }
  }
 }
 for(const q of [23,31,47,61,101])for(const k of [5,7,9,12,16])if(k<=q)for(let rep=0;rep<6;rep++){
  const A=new Set(Array.from({length:q},(_,i)=>i).filter(()=>rng()%100<70+5*rep));
  const D=[],S=[];
  for(let d=1;d<q;d++){const start=rng()%q;for(let j=0;j<q;j++){const x=(start+j)%q;if(Array.from({length:k},(_,i)=>(x+i*d)%q).every(y=>A.has(y))){D.push(d);S.push(x);break}}}
  check(D,k,S,q);
 }
 for(const n of [12,24,36,60,100])for(const k of [5,9,13,20])for(let rep=0;rep<4;rep++){
  const D=Array.from({length:n},(_,i)=>i+1);
  const S=D.map(d=>[0,-d*Math.floor(k/2),(d%5)*d,rng()%20][rep]);
  check(D,k,S,0);check(D,k,S,1000003);
 }
 return {configurations,blocks,survivors,relations,eliminations,integerRelations,primeRelations,multiBlock,deficient,maxBlocks,maxSupport,failures:0};
}
console.log(JSON.stringify(audit(),null,2));
