function makeCNF(n,triples,withArcs){
  let next=1;const clauses=[[1]],fresh=()=>++next,T=1,F=-1;
  function add(...xs){if(xs.includes(T))return;const y=[...new Set(xs.filter(x=>x!==F))];if(y.some(x=>y.includes(-x)))return;clauses.push(y);}
  function threshold(xs,k){
    let old=Array(k+1).fill(F);old[0]=T;
    for(const x of xs){const y=[T];for(let j=1;j<=k;j++){
      const a=old[j],b=old[j-1];if(a===T){y[j]=T;continue;}if(b===F){y[j]=a;continue;}
      if(a===F&&b===T){y[j]=x;continue;}const c=fresh();y[j]=c;
      add(-a,c);add(-x,-b,c);add(-c,a,x);add(-c,a,b);
    }old=y;}return old;
  }
  function exactly(xs,k){const ys=threshold(xs,k+1);add(ys[k]);add(-ys[k+1]);}
  const blanks=Array.from({length:n},()=>Array(n).fill(0)),arcs=Array.from({length:n},()=>Array(n).fill(0));
  for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){
    const b=fresh();blanks[i][j]=blanks[j][i]=b;
    if(withArcs){const u=fresh(),v=fresh();arcs[i][j]=u;arcs[j][i]=v;
      add(b,u,v);add(-b,-u);add(-b,-v);add(-u,-v);}
  }
  for(let i=0;i<n;i++){exactly(blanks[i].filter(Boolean),3);if(withArcs)exactly(arcs[i].filter(Boolean),5);}
  const full=(1<<n)-1,pc=new Uint8Array(1<<n),contained=s=>triples.some(t=>(s&t)===t);
  let covers=0,c4=0;
  for(let s=1;s<=full;s++){pc[s]=pc[s>>1]+(s&1);if(pc[s]!==4)continue;
    const a=[];for(let v=0;v<n;v++)if(s>>v&1)a.push(v);
    if(!contained(full^s)){
      covers++;const bs=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)bs.push(blanks[a[i]][a[j]]);
      for(let i=0;i<6;i++)for(let j=i+1;j<6;j++)add(-bs[i],-bs[j]);
    }
    if(!contained(s)){c4++;const [i,j,k,l]=a;
      for(const [a,b,c,d] of [[i,j,k,l],[i,k,j,l],[i,j,l,k]])add(-blanks[a][b],-blanks[b][c],-blanks[c][d],-blanks[d][a]);
    }
  }
  if(withArcs){
    const ff=Array.from({length:n},()=>new Map());
    function fork(i,j,k){
      const pair=(1<<j)|(1<<k);if(ff[i].has(pair))return ff[i].get(pair);
      const g=fresh(),u=arcs[i][j],v=arcs[i][k];add(-g,u);add(-g,v);add(-u,-v,g);ff[i].set(pair,g);return g;
    }
    for(const t of triples){const a=[];for(let i=0;i<n;i++)if(t>>i&1)a.push(i);
      for(const [u,v,w] of [a,[a[1],a[2],a[0]],[a[2],a[0],a[1]]])add(-arcs[u][v],-arcs[u][w]);}
    for(let s=1;s<=full;s++)if(pc[s]===4&&!contained(s)){
      const a=[];for(let v=0;v<n;v++)if(s>>v&1)a.push(v);
      const fs=[];for(const i of a)for(const j of a)for(const k of a)if(i!==j&&i!==k&&j<k)fs.push(fork(i,j,k));add(...fs);
    }
  }
  return {variables:next,clauses,blanks,arcs,covers,c4};
}
function solveCNF(form,compiled){
  const C=compiled();C._createTheSolver();C._ensureVar(form.variables);
  const max=Math.max(...form.clauses.map(x=>x.length));const ptr=C.allocate(4*(max+1),'i32',C.ALLOC_STACK);
  for(const row of form.clauses){for(let i=0;i<row.length;i++)C.setValue(ptr+i*4,row[i],'i32');C.setValue(ptr+4*row.length,0,'i32');if(!C._addClause(ptr))return {sat:false};}
  if(!C._solve())return {sat:false};const sol=C._getSolution(),bit=v=>v>0&&C.getValue(sol+v-1,'i8')===0;
  const mask=rs=>rs.map(row=>row.reduce((s,v,i)=>s+(bit(v)?1<<i:0),0));
  return {sat:true,blanks:mask(form.blanks),arcs:mask(form.arcs)};
}
module.exports={makeCNF,solveCNF};
