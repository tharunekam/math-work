// Exhaust all directed matrices over F2 and F4, retaining the least rank
// for each pair of masks that say which unordered pairs can fit a zero or one.
function subspaces(n,q) {
  const vectors=q**n;
  const scale=Array.from({length:q},(_,a)=>Array.from({length:vectors},(_,v)=>{
    let z=0, p=1;
    for(let i=0;i<n;i++) {
      const b=Math.floor(v/p)%q;
      const t=q===2?a*b:[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]][a][b];
      z+=p*t;
      p*=q;
    }
    return z;
  }));
  const spaces=[[0]], ids=new Map([['0',0]]), dimension=[0], next=[];
  for(let s=0;s<spaces.length;s++) {
    const basis=spaces[s], row=new Uint16Array(vectors);
    for(let v=0;v<vectors;v++) {
      if(basis.includes(v)){row[v]=s;continue;}
      const all=[];
      for(const p of basis)for(let a=0;a<q;a++)all.push(p^scale[a][v]);
      all.sort((a,b)=>a-b);
      const key=all.join(',');
      if(!ids.has(key)) {ids.set(key,spaces.length);spaces.push(all);dimension.push(dimension[s]+1);}
      row[v]=ids.get(key);
    }
    next.push(row);
  }
  return {next,dimension};
}
function enumerate(n,q) {
  const {next,dimension}=subspaces(n,q);
  const vectors=q**n, pairs=[];
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)pairs.push([i,j]);
  const m=pairs.length, full=(1<<m)-1;
  const masks=Array.from({length:n},(_,i)=>Array.from({length:vectors},(_,v)=>{
    let zero=0,one=0;
    for(let e=0;e<m;e++) {
      const [a,b]=pairs[e], j=a===i?b:b===i?a:-1;
      if(j<0)continue;
      const d=Math.floor(v/q**j)%q;
      if(d!==0)zero|=1<<e;
      if(d!==1)one|=1<<e;
    }
    return zero | (one<<m);
  }));
  const least=new Uint8Array(1<<(2*m));least.fill(255);
  function visit(i,state,key) {
    if(i===n){least[key]=Math.min(least[key],dimension[state]);return;}
    const step=next[state], add=masks[i];
    for(let v=0;v<vectors;v++)visit(i+1,step[v],key|add[v]);
  }
  visit(0,0,0);
  const attained=[];
  for(let key=0;key<least.length;key++)if(least[key]!==255)attained.push([key&full,key>>>m,least[key]]);
  return {n,m,pairs,full,attained,matrices:vectors**n};
}
function optimum(model,edges) {
  const result=Array.from({length:model.n+1},()=>({cost:Infinity,supports:new Set()}));
  for(const [badZero,badOne,rank] of model.attained){
    const mask=((~edges)&badZero)|(edges&badOne);
    let bits=mask, cost=0;
    while(bits){bits&=bits-1;cost++;}
    for(let k=rank;k<=model.n;k++) {
      const best=result[k];
      if(cost>best.cost)continue;
      if(cost<best.cost){best.cost=cost;best.supports.clear();}
      best.supports.add(mask);
    }
  }
  return result;
}
function audit(q,maxN) {
  const models=Array.from({length:maxN+1},(_,n)=>enumerate(n,q));
  let graphs=0, budgets=0, optimumSupports=0;
  for(let n=2;n<=maxN;n++) {
    const model=models[n];
    for(let m=2;m<=n;m++) {
      const old=n-m, before=models[old], b=m*(m-1)/2;
      const index=model.pairs.map(([u,v])=>v<old?before.pairs.findIndex(([x,y])=>u===x&&v===y):-1);
      let clique=0;
      model.pairs.forEach(([u,v],p)=>{if(u>=old)clique|=1<<p;});
      const embed=mask=>index.reduce((out,q,p)=>q>=0&&(mask&(1<<q))?out|(1<<p):out,0);
      for(let g=0;g<=before.full;g++) {
        graphs++;
        const left=optimum(before,g), right=optimum(model,embed(g)|clique);
        for(let k=0;k<=n;k++) {
          budgets++;
          const keep=k===0?null:left[Math.min(old,k-1)], drop=left[Math.min(old,k)];
          const d=Math.min(keep?keep.cost:Infinity,b+drop.cost);
          const supports=new Set();
          if(keep&&keep.cost===d)for(const e of keep.supports)supports.add(embed(e));
          if(b+drop.cost===d)for(const e of drop.supports)supports.add(embed(e)|clique);
          const actual=right[k];optimumSupports+=actual.supports.size;
          if(actual.cost!==d||supports.size!==actual.supports.size||[...supports].some(e=>!actual.supports.has(e)))
            throw Error('clique recursion or optimum support: '+[q,n,m,g,k]);
        }
      }
    }
  }
  return {field:q,orders:models.map(x=>({n:x.n,matrices:x.matrices,masks:x.attained.length})),graphs,budgets,optimumSupports};
}
console.log(JSON.stringify([audit(2,5),audit(4,3)],null,2));
