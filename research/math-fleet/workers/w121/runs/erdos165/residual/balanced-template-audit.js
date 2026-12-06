function templateAudit(){
 const pop=x=>{let n=0;while(x){x&=x-1;n++}return n};
 const bits=(m,n)=>Array.from({length:n},(_,i)=>i).filter(i=>(m>>i)&1);
 const add=(g,u,v)=>{g[u]|=1<<v;g[v]|=1<<u};
 function dpRank(g){const memo=new Map([[0,0]]);function f(s){if(memo.has(s))return memo.get(s);let i=31-Math.clz32(s&-s),t=s&~(1<<i),r=Math.max(f(t),1+f(t&~g[i]));memo.set(s,r);return r}return f((1<<g.length)-1)}
 let rows=[],poolChecks=0,matchingChecks=0;
 for(let m=4;m<=14;m++){
  let mask=(1<<m)-1,b=m-2,d=m-1,A=Array.from({length:m},(_,i)=>i<b?1<<i:i===b?1|(1<<b):mask^(1<<b));
  let rank=m,needed=0,strict=0;
  for(let U=1;U<=mask;U++){
   let L=[],R=[];for(let i=0;i<m;i++){if(!(A[i]&U))L.push(i);else if((A[i]&U)===U)R.push(i)}
   let need=pop(U)+L.length+R.length-m; if(need>1)throw Error("unexpected demand");
   if(need===1){needed++;if(!L.some(i=>R.some(j=>!(A[i]&~A[j]))))throw Error("inclusion witness absent");matchingChecks++}
   if(need<0)strict++;
   poolChecks++;
  }
  let direct=null;if(m<=8){let g=new Array(3*m).fill(0);for(let i=0;i<m;i++)for(let j=0;j<m;j++)add(g,i+m*((A[i]>>j)&1),2*m+j);for(let i=0;i<m;i++)for(let j=0;j<m;j++)if(!(A[i]&~A[j]))add(g,m+i,j);direct=dpRank(g);if(direct!==m)throw Error("direct rank wrong")}
  rows.push({m,rowMasks:A,exteriorSubsets:mask,oneInclusionEdgeDemand:needed,strictEligibleBounds:strict,rankByProof:m,directRank:direct})
 }
 return {scope:"Finite cross-check of explicit all-m mathematical proof. For every nonempty exterior subset check eligible-row count and, if required, actual inclusion edge. Independently construct and compute full augmented graph rank for m=4..8.",poolChecks,matchingChecks,rows,passed:true}
}
console.log(JSON.stringify(templateAudit(), null, 2));
