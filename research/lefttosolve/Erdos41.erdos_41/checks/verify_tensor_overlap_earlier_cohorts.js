function verify(){
"use strict";
const assert=(x,msg="assertion failed")=>{if(!x)throw new Error(msg)};
let seed=104927;const rng=n=>{seed=(Math.imul(1664525,seed)+1013904223)>>>0;return seed%n};
const ct={systems:0,pairs:0,independent_subsets:0,matching_checks:0,actual_B3_triples:0,actual_driver_pairs:0,old_label_pairs:0,anchor_incidence_checks:0,graft_triples:0,residue_class_pairs:0,filtered_cohorts:0};
const prod=x=>x.reduce((v,y)=>v*BigInt(y),1n);
const max=x=>Math.max(...x),min=x=>Math.min(...x);
function graph(P,T){
  const s=P.length,M=T.map(x=>x.length),W=T.map(x=>max(x)-min(x)+max(P)-min(P)+1);
  const set=T.map(x=>new Set(x));const MM=prod(M),WW=prod(W);
  const edges=Array.from({length:s},()=>Array(s).fill(false));
  for(let i=0;i<s;i++)for(let j=i+1;j<s;j++){
    const d=P[j]-P[i];const L=T.map((x,u)=>x.filter(a=>set[u].has(a+d)).length);
    const lp=prod(L); const ok=2n*WW*lp>=MM*MM;edges[i][j]=edges[j][i]=ok;
    if(ok)for(let u=0;u<T.length;u++)assert(2n*WW*BigInt(L[u])>=MM*BigInt(M[u]));
    ct.pairs++;
  }
  for(let mask=1;mask<(1<<s);mask++){
    const inds=[];for(let i=0;i<s;i++)if(mask>>i&1)inds.push(i);
    let indep=true;
    for(let i=0;i<inds.length;i++)for(let j=i+1;j<inds.length;j++)if(edges[inds[i]][inds[j]])indep=false;
    if(indep){assert(BigInt(inds.length+1)*MM<=2n*WW);ct.independent_subsets++;}
  }
  const matched=Array(s).fill(false);
  for(let i=0;i<s;i++)for(let j=i+1;j<s;j++)if(edges[i][j]&&!matched[i]&&!matched[j]){matched[i]=matched[j]=true;}
  const left=matched.filter(x=>!x).length;
  assert(BigInt(left+1)*MM<=2n*WW);
  ct.matching_checks++;ct.systems++;
}
for(let test=0;test<250;test++){
  const s=2+rng(8),k=1+rng(5);
  const P=Array.from({length:s},(_,i)=>i*(1+rng(2)));
  for(let i=1;i<s;i++)P[i]=Math.max(P[i],P[i-1]+1);
  const T=Array.from({length:k},()=>{const x=[];const n=8+rng(20),d=2+rng(7);for(let i=0;i<n;i++)if(rng(10)<d)x.push(i);return x.length?x:[0]});
  graph(P,T);
}
function b3(A,kind){
  let S=new Set();
  for(let i=0;i<A.length;i++)for(let j=i;j<A.length;j++)for(let k=j;k<A.length;k++){
    const v=A[i]+A[j]+A[k];assert(!S.has(v),"B3 collision");S.add(v);ct[kind]++;
  }
}
function donor(p,B=p*4){return Array.from({length:p},(_,t)=>t+B*((t*t)%p)+B*B*((t*t*t)%p))}
for(const p of [17,23,31,43,59,71]){
  const A=donor(p);b3(A,"actual_B3_triples");
  for(let rep=0;rep<24;rep++){
    const ids=Array.from({length:p},(_,i)=>i);
    for(let i=p-1;i>0;i--){const j=rng(i+1);[ids[i],ids[j]]=[ids[j],ids[i]];}
    const P=ids.slice(0,4),E=ids.slice(4); const m=E.length;
    const roles=[[],[],[]];E.forEach((v,i)=>roles[i%3].push(v));
    const T=new Map();
    for(const x of roles[0])for(const y of roles[1])for(const z of roles[2]){
      const t=A[x]+A[y]+A[z];assert(!T.has(t));T.set(t,[x,y,z]);
    }
    for(let i=0;i<P.length;i++)for(let j=i+1;j<P.length;j++){
      const d=A[P[j]]-A[P[i]],inc=Array(p).fill(0);
      ct.actual_driver_pairs++;
      for(const [t,U] of T){const V=T.get(t-d);if(!V)continue;
        assert(new Set([...U,...V]).size===6,"shared old anchor");
        assert(A[P[i]]+U.reduce((v,z)=>v+A[z],0)===A[P[j]]+V.reduce((v,z)=>v+A[z],0));
        for(const x of [...U,...V])inc[x]++;
        ct.old_label_pairs++;
      }
      for(const x of E){assert(inc[x]<=2*m*m);ct.anchor_incidence_checks++;}
    }
  }
}
for(const p of [5,7,11,13,17,19,23,31]){
  const old=[0,1,4],B=16*p;
  const fresh=Array.from({length:p},(_,t)=>4*p+(t*t*t)%p+B*((t*t)%p)+B*B*t);
  b3(old.concat(fresh),"graft_triples");
  for(let j=0;j<7;j++){
    const mod=2**(j+1),w=Math.floor((2**j-1)/3)+1;
    const bins=Array.from({length:Math.ceil(mod/w)},()=>[]);
    assert(bins.length<=6);
    for(const t of fresh)bins[Math.floor((t%mod)/w)].push(t);
    bins.sort((a,b)=>b.length-a.length);
    const E=bins[0];assert(6*E.length>=p);
    const S=new Set();
    for(const x of E)for(const y of E)for(const z of E)S.add((x+y+z)%mod);
    for(const x of S)assert(!S.has((x+mod/2)%mod));
    ct.filtered_cohorts++;
  }
}
for(let k=2;k<=9;k++){
  const s=2**k;
  for(let a=0;a<s;a++)for(let b=a+1;b<s;b++){
    let d=b-a,j=0;while(d%2===0){j++;d/=2;}
    assert(j<k && (b-a)%(2**(j+1))===2**j);ct.residue_class_pairs++;
  }
}
return ct;
}
console.log(JSON.stringify(verify()));
