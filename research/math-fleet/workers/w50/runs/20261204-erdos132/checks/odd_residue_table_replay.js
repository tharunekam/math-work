function replay(){
 const digits=a=>[a%3,Math.floor(a/3)%3,Math.floor(a/9)];
 const enc=v=>v.reduce((s,x,i)=>s+((x%3+3)%3)*3**i,0);
 const add=(a,b)=>enc(digits(a).map((x,i)=>x+digits(b)[i]));
 const neg=a=>enc(digits(a).map(x=>-x));
 const sub=(a,b)=>add(a,neg(b));
 const mul=(a,b)=>{let x=digits(a),y=digits(b),v=Array(5).fill(0);for(let i=0;i<3;i++)for(let j=0;j<3;j++)v[i+j]+=x[i]*y[j];for(let i=4;i>=3;i--){v[i-3]+=v[i];v[i-2]+=v[i];}return enc(v.slice(0,3));};
 const M=Array.from({length:27},(_,a)=>Array.from({length:27},(_,b)=>mul(a,b)));
 const A=Array.from({length:27},(_,a)=>Array.from({length:27},(_,b)=>add(a,b)));
 const S=Array.from({length:27},(_,a)=>Array.from({length:27},(_,b)=>sub(a,b)));
 const sq=a=>M[a][a];const assert=(b,msg)=>{if(!b)throw Error(msg);};
 const nonzero=Array.from({length:26},(_,i)=>i+1);
 for(const a of nonzero)assert(new Set(M[a]).size===27,"not field");
 const q=(c,x,y)=>A[sq(x)][M[c][sq(y)]];
 let chart=0,classes=[0,0],zero=0;
 for(const c of nonzero){
  const pos=nonzero.find(s=>sq(s)===c);
  const negs=nonzero.find(s=>neg(sq(s))===c);
  assert(Boolean(pos)!==Boolean(negs),"squareclasses");
  classes[pos?0:1]++;
  const s=pos||negs;
  const image=new Set();
  for(let x=0;x<27;x++)for(let y=0;y<27;y++){
    const sy=M[s][y];
    let u,v,n;
    if(pos){u=x;v=sy;n=A[sq(u)][sq(v)];}else{u=A[x][sy];v=S[x][sy];n=M[u][v];}
    assert(n===q(c,x,y),"chart norm");
    image.add(u*27+v);chart++;
  }
  assert(image.size===729,"chart bijection");
 }
 for(let x=0;x<27;x++)for(let y=0;y<27;y++){assert(q(0,x,y)===sq(x),"rank-one");zero++;}
 let diagonal=0;
 for(const d of nonzero){
   const gii=sub(mul(2,mul(d,add(d,d))),sq(d));
   const gij=sub(mul(2,mul(d,sub(add(d,d),d))),sq(d));
   assert(gii===0&&gij===sq(d)&&sq(gij)!==0,"equidistant contradiction");diagonal++;
 }
 const P=Array.from({length:9},(_,i)=>[i%3,Math.floor(i/3)]);
 let gram=0,reconstruct=0,rankzero=0,rankone=0,nonunitanchors=0;
 for(let c=0;c<3;c++)for(const b of P){
   const norm=(u,v)=>q(c,S[u[0]][v[0]],S[u[1]][v[1]]);
   const a=[0,0],d=norm(a,b);if(d===0){nonunitanchors++;continue;}
   const marks=P.map(i=>sub(add(d,norm(a,i)),norm(b,i)));
   const G=P.map((i,j)=>P.map((k,l)=>sub(mul(2,mul(d,sub(add(norm(a,i),norm(a,k)),norm(i,k)))),mul(marks[j],marks[l]))));
   let t=G.findIndex((r,j)=>r[j]!==0);
   let weight=0,Y=P.map(()=>0);
   if(t!==-1){rankone++;weight=nonzero.find(x=>M[x][G[t][t]]===1);Y=G.map(r=>r[t]);}
   else rankzero++;
   for(let i=0;i<9;i++)for(let j=0;j<9;j++){
    assert(G[i][j]===M[weight][M[Y[i]][Y[j]]],"weighted rank");gram++;
    assert(q(weight,S[marks[i]][marks[j]],S[Y[i]][Y[j]])===M[d][norm(P[i],P[j])],"reconstruct");reconstruct++;
   }
 }
 return {field:"F3[t]/(t^3-t-1)",nonzeroSquareclasses:classes,chartNormAndBijectionChecks:chart,rankOneNormChecks:zero,equidistantContradictions:diagonal,primeFieldRankZeroCharts:rankzero,primeFieldRankOneCharts:rankone,primeFieldExcludedZeroAnchors:nonunitanchors,primeFieldWeightedFactorChecks:gram,primeFieldReconstructionChecks:reconstruct,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
