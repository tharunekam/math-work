// Independent finite audit of two-outlier rigidity and dual ranks. Not a general proof.
function audit(){
  const range=n=>Array.from({length:n},(_,i)=>i);
  const xor=a=>a.reduce((x,y)=>x^y,0);
  const comb=function*(a,k,i=0,p=[]){if(k===0){yield p;return;}for(let j=i;j<=a.length-k;j++)yield*comb(a,k-1,j+1,[...p,a[j]]);};
  function rank(rows){let p=new Map();for(let x of rows){while(x){let k=x.toString(2).length;if(p.has(k))x^=p.get(k);else{p.set(k,x);break;}}}return p.size;}
  function gap(A,m){
    A=[...A].sort((a,b)=>a-b);
    let idx=new Map(),edges=[],i=0;
    for(const [a,b] of comb(A,2)){idx.set(a*256+b,1n<<BigInt(i++));edges.push([a,b]);}
    let line=new Map(),eq=[];
    for(const [a,b,c] of comb(A,3)){
      let L=[a^b,a^c,b^c].sort((a,b)=>a-b).join(",");
      let row=idx.get(a*256+b)^idx.get(a*256+c)^idx.get(b*256+c);
      if(line.has(L))eq.push(row^line.get(L));else line.set(L,row);
    }
    let deps=[],directions=new Map();
    for(let i=0;i<edges.length;i++){
      let [a,b]=edges[i],u=a^b,key=(1<<m)|a,v=1n<<BigInt(i);
      if(!directions.has(u))directions.set(u,new Map());
      let p=directions.get(u);
      while(key){let k=31-Math.clz32(key);if(p.has(k)){let [q,w]=p.get(k);key^=q;v^=w;}else{p.set(k,[key,v]);break;}}
      if(key===0)deps.push(v);
    }
    let p=new Map(),cycles=[];
    for(let v of deps){
      let z=0n;
      for(let i=0;i<edges.length;i++)if(v&(1n<<BigInt(i))){let [a,b]=edges[i];z^=(1n<<BigInt(a))^(1n<<BigInt(b));}
      while(z){let k=z.toString(2).length;if(p.has(k)){let [q,w]=p.get(k);z^=q;v^=w;}else{p.set(k,[z,v]);break;}}
      if(!z)cycles.push(v);
    }
    return rank(eq.concat(cycles))-rank(eq);
  }
  let sets=0,rigidityPairs=0,fullDependencies=0,rankChecks=0,nontrivialCircuitSets=0;
  function check(A,m,checkRank=true){
    A=[...A].sort((a,b)=>a-b);let N=1<<m,S=new Set(A);
    let data=[];
    for(let u=1;u<N;u++){
      let rep=A.filter(x=>x<(x^u)&&S.has(x^u)),un=A.filter(x=>!S.has(x^u));
      if(un.length===2)data.push({u,un,dep:rep.length%2===0&&[0,u].includes(xor(rep))});
    }
    for(let a of data)if(a.dep){fullDependencies++;for(let b of data){if(a.u===b.u)continue;rigidityPairs++;if(a.un.join()!==b.un.join())throw Error("rigidity failed "+A);}}
    if(data.some(a=>a.dep))nontrivialCircuitSets++;
    sets++;
    if(checkRank){rankChecks++;if(gap(A,m)!==0)throw Error("UF failed "+A);}
  }
  for(const A of comb(range(16),14))check(A,4);
  let state=1632026;
  function next(n){state=(Math.imul(state,1664525)+1013904223)>>>0;return Math.floor(state*n/4294967296);}
  function sample(a,k){a=[...a];for(let i=0;i<k;i++){let j=i+next(a.length-i);[a[i],a[j]]=[a[j],a[i]];}return a.slice(0,k);}
  for(let m of [5,6,7]){
    let N=1<<m;
    for(let i=0;i<400;i++){
      let u=1+next(N-1),reps=range(N).filter(x=>x<(x^u));
      let B=sample(reps,6).flatMap(x=>[x,x^u]),S=new Set(B);
      let A=B.concat(sample(range(N).filter(x=>!S.has(x)),2));
      check(A,m);
    }
    // Random 3-flat unions with exactly fourteen points, or pad a twelve-point union.
    for(let i=0;i<200;i++){
      let u=1+next(N-1),v=1+next(N-1);
      while(v===u)v=1+next(N-1);
      let H=[0,u,v,u^v], w=sample(range(N).filter(x=>!H.includes(x)),1)[0],
          z=sample(range(N).filter(x=>!H.includes(x)&&!H.includes(x^w)),1)[0];
      let a=next(N),B=[...new Set(H.flatMap(x=>[x^a,x^a^w,x^a^z]))],S=new Set(B);
      check(B.concat(sample(range(N).filter(x=>!S.has(x)),14-B.length)),m);
    }
    for(let i=0;i<150;i++)check(sample(range(N),14),m);
  }
  return {sets,rigidityPairs,fullDependencies,rankChecks,nontrivialCircuitSets};
}
console.log(JSON.stringify(audit(),null,2));
