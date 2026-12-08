// Exact finite-field and coefficient-matrix replay; no external packages.
function replay(){
 const mod=x=>((x%3)+3)%3;
 const add=(a,b)=>mod(a%3+b%3)+3*mod(Math.floor(a/3)+Math.floor(b/3));
 const neg=a=>mod(-(a%3))+3*mod(-Math.floor(a/3));
 const sub=(a,b)=>add(a,neg(b));
 const mul=(a,b)=>mod((a%3)*(b%3)-Math.floor(a/3)*Math.floor(b/3))+3*mod((a%3)*Math.floor(b/3)+Math.floor(a/3)*(b%3));
 const pts=Array.from({length:81},(_,i)=>[Math.floor(i/9),i%9]);
 const sq=new Set(Array.from({length:8},(_,i)=>mul(i+1,i+1)));
 const delta=Array.from({length:8},(_,i)=>i+1).find(x=>!sq.has(x));
 const lab=pts.map(a=>pts.map(b=>{let x=sub(a[0],b[0]),y=sub(a[1],b[1]);return sub(mul(x,x),mul(delta,mul(y,y)))}));
 const hist={},examples={};let nodes=0, cases=0;
 for(let a=1;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++)for(let d=c+1;d<9;d++){
  let pal=[a,b,c,d]; const ok=lab.map(row=>row.map(v=>pal.includes(v)));
  let best=0,witness=[];
  function go(chosen,P){
   nodes++;if(chosen.length>best){best=chosen.length;witness=chosen.slice()}
   while(P.length){if(chosen.length+P.length<=best)return;
    const v=P.pop();go([...chosen,v],P.filter(w=>ok[v][w]));
   }
  }
  go([0],Array.from({length:80},(_,i)=>i+1).filter(i=>ok[0][i]));
  if(!witness.every((u,i)=>witness.slice(i+1).every(v=>ok[u][v])))throw Error("invalid witness");
  if(best>9)throw Error("counterexample");
  hist[best]=(hist[best]||0)+1;examples[best]??={pal,witness};cases++;
 }
 // independently build exact monomial translation coefficient matrix over F3
 const S=[0,1,3,4],E=[];
 for(let i=0;i<=4;i++)for(let j=0;j<=4;j++)if((S.includes(i)&&S.includes(j))||(i<=2&&j<=2))E.push([i,j]);
 const bin=(n,k)=>k<0||k>n?0:n===0?1:Math.round([1,1,2,6,24][n]/([1,1,2,6,24][k]*[1,1,2,6,24][n-k]));
 function rank(M){M=M.map(r=>r.slice());let r=0,det=1;
 for(let c=0;c<M[0].length&&r<M.length;c++){let i=M.findIndex((v,k)=>k>=r&&v[c]!==0);if(i<0)continue;
 if(i!==r){[M[i],M[r]]=[M[r],M[i]];det=mod(-det)}
 const v=M[r][c];det=mod(det*v);M[r]=M[r].map(x=>mod(x*v));
 for(let k=r+1;k<M.length;k++){const f=M[k][c];M[k]=M[k].map((x,j)=>mod(x-f*M[r][j]))}r++;
 }return [r,r===M.length?det:0]}
 let matrices=0, rowchecks=0;
 for(let A=0;A<3;A++)for(let B=0;B<3;B++)for(let C=0;C<3;C++)for(let D=0;D<3;D++){
  const coeff=[D,-C,B,-A,1];
  const M=E.map(([i,j])=>E.map(([u,v])=>i+u===j+v&&i+u<=4?mod(coeff[i+u]*bin(i+u,i)*bin(j+v,j)*((-1)**(u+v))):0));
  let idx=(i,j)=>E.findIndex(p=>p[0]===i&&p[1]===j);
  for(const [i,j,u,v,f] of [[2,2,4,4,B],[2,1,4,3,2*B],[1,2,3,4,2*B]]){
   for(let k=0;k<E.length;k++){if(M[idx(i,j)][k]!==mod(f*M[idx(u,v)][k]))throw Error("row");rowchecks++}
  }
  const keep=E.map((_,i)=>i).filter(i=>![[2,2],[2,1],[1,2]].some(p=>p[0]===E[i][0]&&p[1]===E[i][1]));
  const reduced=keep.map(i=>keep.map(j=>M[i][j]));
  const [rr,dd]=rank(reduced);
  if(rr!==(B===0?16:18)||dd!==mod(-B*B))throw Error("rank/det");
  matrices++;
 }
 return {field:"F3[i]/(i^2+1)",delta,palettes:cases,maximum_clique_histogram:hist,examples,search_nodes:nodes,coefficient_matrices:matrices,dependent_row_entries:rowchecks,failures:0};
}
console.log(JSON.stringify(replay(),null,2));
