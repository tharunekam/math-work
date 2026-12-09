/* Exact finite regression for PersistentUniversalLiftTransport.md.
 Synthetic finite groups check algebra only; donors checked individually, not a common B3 parent. */
function main(){
 const stats={tensorCases:0,tensorCells:0,exactOverlapIdentities:0,nonvacuousTensor:0,positiveLiftPairs:0,donors:0,tripleLabels:0,properRecords:0,nonproperRecords:0,incidenceChecks:0,disjointChecks:0,chainCases:0,subgroups:0,cayleyChecks:0,zeroFibreChecks:0,telescopeChecks:0,stableKernelChecks:0,strictDrops:0,equalImageDrops:0,persistentChecks:0};
 const check=(b,msg)=>{if(!b)throw Error(msg)};
 let rng=183017;const rand=n=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return rng%n};
 const seq=n=>Array.from({length:n},(_,i)=>i);
 const same=(a,b)=>a.size===b.size&&[...a].every(x=>b.has(x));
 const grp=(q,m)=>{
  const ev=x=>Math.floor(x/m),z=x=>x%m;
  const add=(x,y)=>((ev(x)+ev(y))%q)*m+(z(x)+z(y))%m;
  const sub=(x,y)=>((ev(x)-ev(y)+q)%q)*m+(z(x)-z(y)+m)%m;
  const sum=(A,B)=>new Set([...A].flatMap(a=>[...B].map(b=>add(a,b))));
  const diff=(A,B)=>new Set([...A].flatMap(a=>[...B].map(b=>sub(a,b))));
  const times=(A,h)=>{let R=new Set([0]);for(let i=0;i<h;i++){let N=sum(R,A);if(same(N,R)&&A.has(0))return R;R=N}return R};
  const closure=A=>{let R=new Set([0]),B=new Set([0,...A,...[...A].map(x=>sub(0,x))]);for(;;){let N=sum(R,B);if(same(N,R))return R;R=N}};
  return{ev,add,sub,sum,diff,times,closure};
 };
 for(let q of [7,11,19,29])for(let m of [1,2,3,5])for(let t=0;t<20;t++){
   let {ev,add,sub,sum}=grp(q,m);
   let S=new Set(seq(q).filter(()=>rand(5)<4).map(x=>x*m+rand(m))),T=new Set(seq(q).filter(()=>rand(5)<4).map(x=>x*m+rand(m)));
   if(!S.size||!T.size)continue;
   let F=new Set(seq(q).filter(()=>rand(3)<2).map(x=>x*m+rand(m)));if(F.size<2)continue;
   let U=sum(S,F),V=sum(T,F),occ=new Map(),H=F.size,L=S.size*T.size;
   for(let f of F)for(let s of S)for(let v of T){let key=add(s,f)*q*m+add(v,f);occ.set(key,(occ.get(key)||0)+1)}
   let sq=[...occ.values()].reduce((s,v)=>s+v*v,0),over=H*L,max=0;
   let ri=(A,g)=>[...A].filter(x=>A.has(add(x,g))).length;
   for(let f of F)for(let f2 of F)if(f!==f2){
     let g=sub(f2,f),a=ri(S,g),b=ri(T,g);over+=a*b;max=Math.max(max,a*b);
     check(ev(g)!==0,"shift eval");stats.exactOverlapIdentities++;
     if(a*b>0)stats.positiveLiftPairs++;
   }
   check(sq===over,"tensor identity");check(sq*U.size*V.size>=H*H*L*L,"Cauchy");
   if(H*L>=2*U.size*V.size){check(2*max*U.size*V.size>=L*L,"nonvacuous tensor");stats.nonvacuousTensor++}
   stats.tensorCases++;stats.tensorCells+=occ.size;
 }
 function triples(A,repeat){let R=[];for(let i=0;i<A.length;i++)for(let j=repeat?i:i+1;j<A.length;j++)for(let k=repeat?j:j+1;k<A.length;k++)R.push({v:A[i]+A[j]+A[k],ids:[i,j,k]});return R}
 for(let t=0;t<16;t++){
  let A=[0,1+t%3];while(A.length<8+t%5){let x=A.at(-1)+1;for(;;x++){let B=[...A,x],T=triples(B,true);if(new Set(T.map(z=>z.v)).size===T.length){A=B;break}}}
  let all=triples(A,true);check(new Set(all.map(x=>x.v)).size===all.length,"genuine B3");let T=triples(A,false),m=2+t%5,mark=A.map(()=>rand(m));for(let z of T)z.z=z.ids.reduce((s,i)=>s+mark[i],0)%m;
  let groups=new Map(),n=A.length;
  for(let x of T)for(let y of T)if(x.v>y.v){let g=[x.v-y.v,(x.z-y.z+m)%m].join(","),ls=groups.get(g)||[];ls.push([x,y]);groups.set(g,ls)}
  for(let rs of groups.values()){
   let proper=[],non=0,inc=Array(n).fill(0);
   for(let [x,y] of rs){let support=new Set([...x.ids,...y.ids]);for(let i of support)inc[i]++;if(support.size===6){proper.push(support);stats.properRecords++}else{non++;stats.nonproperRecords++}}
   check(non<=2*n*n,"nonproper");for(let x of inc){check(x<=n*n,"site cap");stats.incidenceChecks++}
   let chosen=[];for(let s of proper)if(chosen.every(a=>[...s].every(i=>!a.has(i))))chosen.push(s);
   check(chosen.length*6*n*n>=rs.length-2*n*n,"packing");stats.disjointChecks++;
   if(rs.length>8*n*n)check(chosen.length>=2,"disjoint pair");
  }
  stats.donors++;stats.tripleLabels+=all.length;
 }
 for(let q of [5,8,12,15])for(let m of [2,3,4])for(let t=0;t<16;t++){
   const {ev,add,sub,sum,diff,times,closure}=grp(q,m);
   let A=new Set(seq(q*m).filter(()=>rand(4)<3));if(!A.size)A.add(0);
   let chain=[A];for(let j=0;j<4;j++){let B=new Set([...chain.at(-1)].filter(()=>rand(3)>0));if(!B.size)B.add([...chain.at(-1)][0]);chain.push(B)}
   let rows=chain.map(V=>{let S=times(V,3),B=diff(S,S),H=closure(B),I=new Set([...H].map(ev)),K=new Set([...H].filter(x=>ev(x)===0));return{V,S,B,H,I,K}});
   let M=Math.max(...rows.map(r=>Math.floor(q/new Set([...r.S].map(ev)).size))),h=2*M;
   let previous=null;
   for(let r of rows){
    let hb=times(r.B,h);check(same(new Set([...hb].map(ev)),r.I),"Cayley image");stats.cayleyChecks++;
    let Z=new Set([...times(r.B,3*h)].filter(x=>ev(x)===0));check(same(closure(Z),r.K),"zero fibre generation");stats.zeroFibreChecks++;
    let section=new Map();for(let x of hb)if(!section.has(ev(x)))section.set(ev(x),x);section.set(0,0);
    for(let t of r.I)for(let u of r.I){check(Z.has(sub(sub(section.get((t+u)%q),section.get(t)),section.get(u))),"section defect");stats.telescopeChecks++}
    for(let b of r.B){check(Z.has(sub(b,section.get(ev(b)))),"residual");stats.telescopeChecks++}
    if(previous){check([...r.H].every(x=>previous.H.has(x)),"nested");check([...Z].every(x=>previous.Z.has(x)),"nested Z");
      if(same(r.I,previous.I)&&same(r.K,previous.K)){check(same(r.H,previous.H),"same image/kernel");stats.stableKernelChecks++}
      if(!same(r.H,previous.H)){stats.strictDrops++;if(same(r.I,previous.I))stats.equalImageDrops++}
    }
    r.Z=Z;previous=r;stats.subgroups++;
   }
   let last=rows.at(-1);let R=0,L=new Set([0]),D=diff(last.V,last.V);
   while(!same(L,last.H)){L=sum(L,D);R++;check(R<=q*m,"finite diameter")}
   for(let r of rows){let P=times(diff(r.V,r.V),R);for(let x of last.H){check(P.has(x),"persistent representation");stats.persistentChecks++}}
   stats.chainCases++;
 }
 return stats;
}
console.log(JSON.stringify(main(),null,2));
