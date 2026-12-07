import {negativeDirection} from './negative-direction.mjs';

/**
 * Reduce a symmetric integer quadratic form on the nonnegative orthant to
 * negative connected components and maximal cliques of pairs that can
 * coexist in a normalized minimum with minimal support.
 */
export function reducePrincipalCliques(Q, maxOrder = 14) {
  const n = Q.length;
  if (!n || Q.some((row,i) => row.length !== n ||
      row.some((a,j) => typeof a !== 'bigint' || a !== Q[j][i]))) {
    throw Error('Expected a nonempty symmetric integer matrix.');
  }
  const full = Array.from({length:n}, (_,i)=>i);
  for (const i of full) {
    if (Q[i][i] < 0n) {
      return {negative: full.map(j=>j===i?1n:0n)};
    }
    if (Q[i][i] === 0n) {
      const j = full.find(j=>Q[i][j]<0n);
      if (j!==undefined) {
        const x=Array(n).fill(0n);
        x[j]=1n;
        x[i]=1n+Q[j][j]/(-2n*Q[i][j]);
        if (x[i]<=0n) x[i]=1n;
        return {negative:x};
      }
    }
  }
  const seen=new Set(), blocks=[], cliques=[];
  for (const i of full) {
    if (seen.has(i)) continue;
    const comp=[i];
    seen.add(i);
    for (let j=0;j<comp.length;j++) {
      const row=Q[comp[j]];
      for(const k of full) if(row[k]<0n&&!seen.has(k)) {
        seen.add(k);
        comp.push(k);
      }
    }
    if(comp.length>1) blocks.push(comp);
  }
  const popcount=x=>{let c=0;while(x){x&=x-1n;c++;}return c;};
  for (const comp of blocks) {
    const bit=comp.map((_,j)=>1n<<BigInt(j));
    const A=comp.map((i,k)=>comp.reduce((a,j,p)=>{
      const v=Q[i][j];
      return k!==p && (v<0n || v*v<Q[i][i]*Q[j][j]) ? a|bit[p] : a;
    },0n));
    function visit(r,P,X) {
      if(!P){
        if(!X && r.length>1) cliques.push(r);
        return;
      }
      let best=-1,win=-1;
      for(let j=0;j<comp.length;j++) if((P|X)&bit[j]){
        const score=popcount(A[j]&P);
        if(score>best){best=score;win=j;}
      }
      const next=P&~A[win];
      for(let j=0;j<comp.length;j++) if(next&bit[j]){
        visit(r.concat(comp[j]),P&A[j],X&A[j]);
        P^=bit[j];
        X|=bit[j];
      }
    }
    visit([],(1n<<BigInt(comp.length))-1n,0n);
  }
  const largest=Math.max(0,...cliques.map(g=>g.length));
  if(largest>maxOrder) return {blocks,cliques,largest,needsLarger:true};
  for(const g of cliques) {
    const sub=g.map(i=>g.map(j=>Q[i][j]));
    const witness=negativeDirection(sub);
    if(witness){
      const x=Array(n).fill(0n);
      g.forEach((v,j)=>{x[v]=witness[j];});
      return {negative:x,blocks,cliques,largest};
    }
  }
  return {blocks,cliques,largest,copositive:true};
}
