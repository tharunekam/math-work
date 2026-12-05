"use strict";

function fibWalk(p,T){let a=0n,b=1n;const f=[];for(let i=0;i<T;i++){f.push(a);[a,b]=[b,(a+b)%p]}if(a!==0n||b!==1n)throw Error("invalid period");return f}
function stripData(table,T,par,hi,axis){
 const ps=table.periods.filter(([p,t])=>T%t===0),pairs=[];
 for(let j=2;j<=hi;j++)for(let a=0;a<T;a++){
   for(const [i,t]of axis==="both"?[[a,j],[j,a]]:axis==="t"?[[a,j]]:[[j,a]]){
   const os=i%3!==0,ot=t%3!==0;if((os||ot)&&(Number(os)+Number(ot))%2!==par)pairs.push([i,t])}
 }
 const base=ps.map(([v,t])=>{const p=BigInt(v),f=fibWalk(p,t),ids=new Map,vals=[],groups=[];
   const labels=pairs.map(([i,j],n)=>{const value=(f[i%t]+f[j%t]**2n)%p;let word=ids.get(value);
    if(word===undefined){word=vals.length;vals.push(value);ids.set(value,word);groups.push([])}groups[word].push(n);return word});
   return {p:v,t,vals,groups,labels:Uint32Array.from(labels)}
 });return{ps,base,pairs,T,par,hi,axis};
}
function stripSolve(d,tries,seed=4021){
 let state=seed>>>0;function next(x){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%x}
 const {base,pairs}=d,N=pairs.length,C=base.length;
 let min=N+1,best=null;
 for(let start=0;start<tries;start++){
  const counts=new Uint8Array(N),sel=new Int32Array(C).fill(-1),ids=Array.from({length:C},(_,i)=>i);
  function weight(j,x,v){if(x>=0)for(const i of base[j].groups[x])counts[i]+=v}
  let last=N+1,flat=0;
  for(let rd=0;rd<120;rd++){
    if(rd>0||start%3)for(let u=C-1;u>0;u--){let v=next(u+1);[ids[u],ids[v]]=[ids[v],ids[u]]}
    for(const j of ids){
     const q=base[j];weight(j,sel[j],-1);
     const freq=new Uint32Array(q.vals.length);for(let i=0;i<N;i++)if(!counts[i])freq[q.labels[i]]++;
     let top=-1,chosen=-1,ties=0;for(let u=0;u<freq.length;u++){if(freq[u]>top){chosen=u;top=freq[u];ties=1}else if(freq[u]===top&&next(++ties)===0)chosen=u}
     if(chosen>=0){sel[j]=chosen;weight(j,chosen,1)}
    }
    let missing=0;for(let i=0;i<N;i++)if(!counts[i])missing++;
    if(missing<min){min=missing;best=Array.from(sel,(id,j)=>[base[j].p,base[j].t,String(base[j].vals[id])]);if(!missing)return{missing,best,start,rd,N}}
    if(last===missing)flat++;else flat=0;last=missing;
    if(flat>=5){const remove=2+next(Math.max(1,Math.floor(C/3)));
     for(let l=0;l<remove;l++){let j=next(C);weight(j,sel[j],-1);sel[j]=-1}flat=0}
  }
 }
 return {missing:min,best,N};
}

function walkCover(d,initial,steps,seed){
 let state=seed>>>0;function next(x){state^=state<<13;state^=state>>>17;state^=state<<5;return (state>>>0)%x}
 const {base,pairs}=d,N=pairs.length,C=base.length,counts=new Uint8Array(N),sel=new Int32Array(C),pen=new Float64Array(N).fill(1),changed=new Int32Array(C).fill(-100),ids=Array.from({length:N},(_,i)=>i),old=new Map(initial.map(([p,t,r])=>[p,r]));
 for(let j=0;j<C;j++){const b=base[j],v=b.vals.findIndex(r=>String(r)===old.get(b.p));sel[j]=v<0?next(b.vals.length):v;for(const i of b.groups[sel[j]])counts[i]++}
 let best=N+1,bestSol=null,since=0,missing=[];
 for(let iteration=0;iteration<=steps;iteration++){
  missing=[];for(let i=0;i<N;i++)if(!counts[i])missing.push(i);
  if(missing.length<best){best=missing.length;bestSol=Array.from(sel,(val,j)=>[base[j].p,base[j].t,String(base[j].vals[val])]);since=0;if(!best)break}else since++;
  const target=missing[next(missing.length)],choices=[];let top=-1e99;
  for(let j=0;j<C;j++){const b=base[j],id=b.labels[target];let gain=0,loss=0;
   for(const i of b.groups[id])if(!counts[i])gain+=pen[i];
   for(const i of b.groups[sel[j]])if(counts[i]===1)loss+=pen[i];
   let score=gain-loss;if(iteration-changed[j]<3)score-=8;
   choices.push([j,id,score]);if(score>top)top=score;
  }
  const poss=next(100)<10?choices:choices.filter(x=>x[2]===top);
  const [j,id]=poss[next(poss.length)];for(const i of base[j].groups[sel[j]])counts[i]--;sel[j]=id;for(const i of base[j].groups[id])counts[i]++;changed[j]=iteration;
  if(top<=0&&next(3)===0)for(const i of missing)pen[i]+=1;
  if(iteration%512===511)for(let i=0;i<N;i++)pen[i]=0.8*pen[i]+0.2;
 }
 return{missing:best,best:bestSol,N};
}

function pop(n){let c=0;while(n){n&=n-1n;c++}return c}
function egcd(a,b){let s=1n,t=0n;while(b){const q=a/b;[a,b]=[b,a-q*b];[s,t]=[t,s-q*t]}if(a!==1n)throw Error("noncoprime CRT");return s}
function lift(r,m,s,p){const u=((s-r)*egcd(m,p)%p+p)%p;return[r+m*u,m*p]}
function walk(n,T){const q=BigInt(n),f=[];let a=0n,b=1n;for(let i=0;i<T;i++){f.push(a);[a,b]=[b,(a+b)%q]}if(a!==0n||b!==1n)throw Error("bad period");return f}
function chart(T,par,pp){
 let odd=0n,even=0n;for(let i=0;i<T;i++){if(i%3)odd|=1n<<BigInt(i);else even|=1n<<BigInt(i)}
 const groups=pp.map(([ps,u,rs])=>{const p=BigInt(ps),r=BigInt(rs);if(T%u||r<0n||r>=p)throw Error("invalid certificate row");
  const f=walk(p,u),v=new Map(),w=new Map();for(let i=0;i<T;i++){const a=f[i%u],b=a*a%p,k=1n<<BigInt(i);v.set(a,(v.get(a)||0n)|k);w.set(b,(w.get(b)||0n)|k)}return{f,u,p,r,v,w}});
 function analyze(fixedSq){
  const blocked=[];let seed=null,eligibleBlocked=0,pairs=0;
  for(let i=0;i<T;i++){
   const eligible=par?(i%3?odd:0n):(i%3?even:odd);
   let allow=eligible;
   for(const {f,u,p,r,v,w}of groups){const a=f[i%u];allow&=~((fixedSq?v:w).get((r+p-(fixedSq?a*a%p:a))%p)||0n)}
   if(!allow){blocked.push(i);if(eligible)eligibleBlocked++}
   else{pairs+=pop(allow);if(!seed){let j=0;while(!(allow&(1n<<BigInt(j))))j++;seed=fixedSq?[j,i]:[i,j]}}
  }
  let h=1;const set=new Set(blocked);while(h<T+1&&set.has((h+1)%T))h++;
  return{blocked,eligibleBlocked,through:h,pairs,seed};
 }
 return{s:analyze(false),t:analyze(true)};
}
function makeStrip(T,par,pp){
 const grid=chart(T,par,pp);if(!grid.s.seed||grid.s.pairs!==grid.t.pairs)throw Error("grid or local support");
 let r=BigInt(par),M=2n;
 for(const [p,_,a]of pp){[r,M]=lift(r,M,BigInt(a),BigInt(p))}
 const q=433494437n,Q=172,f=walk(q,Q);
 for(let v=2n;v*v<=q;v++)if(q%v===0n)throw Error("auxiliary prime");
 const sums=new Set;for(const a of f)for(const b of f)sums.add((a+b*b)%q);
 const forbidden=new Set;for(const [p]of pp)for(const a of sums)forbidden.add((BigInt(p)+a)%q);
 const seed=grid.s.seed.map(i=>i<2?i+T:i);
 const x=(f[seed[0]%Q]+f[seed[1]%Q]**2n)%q;
 let h=0n;while(forbidden.has(h)||h===x)h++;
 const [z,D]=lift(r,M,h,q);
 return{parity:par,period:T,primeResidues:pp,groundResidue:String(r),groundModulus:String(M),
  auxiliaryPrime:String(q),auxiliaryPeriod:Q,forbiddenCount:forbidden.size,auxiliaryResidue:String(h),residue:String(z),modulus:String(D),seed,
  eligibleSurvivingPairs:grid.s.pairs,blockedLinear:grid.s.blocked,blockedSquared:grid.t.blocked,
  nontriviallyBlockedLinear:grid.s.eligibleBlocked,nontriviallyBlockedSquared:grid.t.eligibleBlocked,
  excludedLinearThrough:grid.s.through,excludedSquaredThrough:grid.t.through}
}
if(require.main===module){
 const [tablePath,period,parity,axis,upper,seed="17"]=process.argv.slice(2);
 const table=JSON.parse(require("node:fs").readFileSync(tablePath,"utf8"));
 const d=stripData(table,Number(period),Number(parity),Number(upper),axis);
 let best=stripSolve(d,3,Number(seed));
 for(let j=0;j<4&&best.missing;j++){const res=walkCover(d,best.best,12000,1954+j);if(res.missing<best.missing)best=res;}
 if(best.missing)console.log(JSON.stringify({uncovered:best.missing}));
 else console.log(JSON.stringify(makeStrip(Number(period),Number(parity),best.best),null,2));
}
