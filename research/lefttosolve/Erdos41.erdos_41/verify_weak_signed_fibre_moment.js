"use strict";
function run(){
 const assert=(b,m)=>{if(!b)throw Error(m)};
 let seed=417218,rand=()=>{seed=(Math.imul(seed,1664525)+1013904223)>>>0;return seed};
 let stats={candidates:0,weak:0,sidon:0,ordinary:0,signedWords:0,signedFibres:0,doubleFibres:0,cycleFibres:0,signedPairs:0,weights:0,weightedAtoms:0,c5:0,c4:0,c3:0,c30:0,anchorChecks:0,doublingExamples:0};
 const put=(M,k,v)=>{let a=M.get(k);if(!a)M.set(k,a=[]);a.push(v)};
 function check(A,planted=false){
  A=[...new Set(A.map(BigInt))].sort((a,b)=>a<b?-1:a>b?1:0);
  const n=A.length;stats.candidates++;
  const P=new Set;
  for(let a=0;a<n;a++)for(let b=a;b<n;b++){let t=A[a]+A[b];if(P.has(t)){assert(!planted,"planted Sidon failure");return}P.add(t)}
  stats.sidon++;
  const T=new Map;
  for(let a=0;a<n;a++)for(let b=a;b<n;b++)for(let c=b;c<n;c++){
    let type=a===c?1:a===b||b===c?3:6, ix=[a,b,c];
    put(T,A[a]+A[b]+A[c],{ix,type});
  }
  for(const L of T.values())if(L.filter(w=>w.type===6).length>1){assert(!planted,"planted squarefree failure");return}
  stats.weak++;
  const C={5:[],4:[],30:[],3:[]}, cnt=new Map;
  for(const L of T.values())for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){
    let x=L[i],y=L[j];assert(x.ix.every(a=>!y.ix.includes(a)),"shared site");
    if(x.type<y.type)[x,y]=[y,x];
    const k=x.type===6?(y.type===3?5:30):y.type===3?4:3;
    C[k].push([x,y]);
    if(k===5){
     let a=y.ix[0]===y.ix[1]?y.ix[0]:y.ix[1],b=y.ix.find(i=>i!==a);
     for(const z of x.ix){let key=a+","+z;cnt.set(key,(cnt.get(key)||0)+1)}
     assert(b!==undefined,"singleton");
    }
  }
  if(Object.values(C).every(x=>!x.length))stats.ordinary++;
  for(const x of cnt.values()){assert(x<=3,"anchor-fibre cap");stats.anchorChecks++}
  stats.c5+=C[5].length;stats.c4+=C[4].length;stats.c3+=C[3].length;stats.c30+=C[30].length;
  const S=new Map;
  for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let c=0;c<n;c++)if(c!==a&&c!==b){put(S,A[a]+A[b]-A[c],{p:[a,b],m:c});stats.signedWords++}
  let one=0,two=0;
  for(const L of S.values()){
   stats.signedFibres++;assert(L.length<=3,"signed cap");
   if(L.length===2)stats.doubleFibres++;
   let arcs=0;
   for(let i=0;i<L.length;i++)for(let j=0;j<i;j++){
    let x=L[i],y=L[j];assert(x.m!==y.m&&!x.p.some(a=>y.p.includes(a)),"same role");
    let q=Number(x.p.includes(y.m))+Number(y.p.includes(x.m));
    assert(q===1||q===2,"missing cross");
    if(q===1)one++;else two++;
    arcs+=q;stats.signedPairs++;
   }
   if(L.length===3){assert(arcs===3,"cycle total");for(const x of L)assert(L.filter(y=>y.p.includes(x.m)).length===1,"cycle outdegree");stats.cycleFibres++}
  }
  assert(one===3*C[5].length&&two===C[4].length,"exact signed pair identity");
  for(let trial=0;trial<4;trial++){
   let w=A.map((_,i)=>BigInt(trial===0?1:trial===1?(rand()%9)-4:trial===2?(i===0?31:rand()%3):(rand()%17)-8));
   let abs=w.map(x=>x<0n?-x:x);
   const sum=(xs)=>xs.reduce((a,b)=>a+b,0n),s2=sum(w.map(x=>x*x)),s4=sum(w.map(x=>x**4n)),s6=sum(w.map(x=>x**6n));
   const val=(word,v)=>word.ix.reduce((p,i)=>p*v[i],1n);
   let energy=0n,diag=0n,absErr=0n;
   for(const L of T.values()){let vals=L.map(x=>BigInt(x.type)*val(x,w));energy+=sum(vals)**2n;diag+=sum(vals.map(v=>v*v));stats.weightedAtoms++}
   assert(diag===6n*s2**3n-9n*s2*s4+4n*s6,"diagonal");
   for(const [k,ls] of Object.entries(C)){
    let raw=sum(ls.map(([x,y])=>val(x,abs)*val(y,abs)));
    let cap=s2*s4;
    assert(k==="4"?2n*raw<=cap:k==="30"?4n*raw<=cap:raw<=cap,"weighted type cap "+k);
    absErr+=sum(ls.map(([x,y])=>2n*BigInt(x.type*y.type)*val(x,abs)*val(y,abs)));
   }
   assert(absErr<=54n*s2*s4,"weighted total cap");
   assert(energy-diag<=absErr&&diag-energy<=absErr,"weighted total error");
   stats.weights++;
  }
  return {C,S};
 }
 for(let m=1;m<1<<13;m++){let A=[];for(let i=0;i<13;i++)if(m>>i&1)A.push(i);check(A)}
 for(let j=0;j<1000;j++){let A=[];let n=4+rand()%9;while(A.length<n){let a=rand()%500;if(!A.includes(a))A.push(a)}check(A)}
 for(let m=2;m<=9;m++){let x=Array.from({length:m},(_,i)=>10n**BigInt(i)),t=10n**BigInt(m),A=[...x,...x.map(x=>2n*x+t)];let r=check(A,true);assert(r.C[4].length>=m*(m-1)/2,"doubled donor");stats.doublingExamples++}
 const x=[1n,20n,400n],t=8000n,y=x.map((a,i)=>t+a-x[(i+2)%3]),A=[...x,...y];
 let r=check(A,true);assert(r.S.get(t).length===3,"sharp signed cap");
 for(let j=0;j<40;j++)check(A.map(a=>a*BigInt(j+1)+BigInt(j*j)),true);
 return stats;
}
console.log(JSON.stringify(run()));
