'use strict';

function verifySevenPointRows(prime) {
  const indices = n => Array.from({length:n}, (_,i) => i);
  const mod = x => (x % prime + prime) % prime;
  const inverse = indices(prime).map(a => a === 0 ? 0 : indices(prime).find(b => a*b%prime === 1));
  const roots = indices(prime).filter(x => mod(x*x-x-4) === 0);
  if (roots.length !== 2) throw Error('The reduction requires two distinct roots');
  const vertices = indices(17);
  const residues = new Set(indices(8).map(j => (j+1)**2%17));
  const adjacent = (i,j) => Number(residues.has((i-j+17)%17));
  const size = mask => mask.toString(2).replaceAll('0','').length;
  const window = indices(7), remaining=vertices.slice(7);
  const selections = indices(1<<10).filter(s=>s<512 && size(s)===5);
  const exponents = indices(128).map(mask=>window.reduce((a,j)=>a+3**j*((mask>>j)&1),0));

  function determinant(input) {
    const a=input.map(row=>row.slice()); let answer=1;
    for(let j=0;j<a.length;j++) {
      let i=j; while(i<a.length && a[i][j]===0) i++;
      if(i===a.length) return 0;
      if(i!==j){[a[i],a[j]]=[a[j],a[i]];answer=mod(-answer);}
      answer=answer*a[j][j]%prime;
      for(let k=j+1;k<a.length;k++) {
        const scale=a[k][j]*inverse[a[j][j]]%prime;
        if(scale) for(let l=j+1;l<a.length;l++) a[k][l]=mod(a[k][l]-scale*a[j][l]);
      }
    }
    return answer;
  }

  function insertRow(pivots, row) {
    while(row.size) {
      let leading=Infinity;
      for(const k of row.keys()) if(k<leading) leading=k;
      const value=row.get(leading), existing=pivots.get(leading);
      if(!existing) {
        const scale=inverse[value];
        for(const [k,c] of row) row.set(k,c*scale%prime);
        pivots.set(leading,row);
        return;
      }
      for(const [k,c] of existing) {
        const next=mod((row.get(k)||0)-value*c);
        if(next) row.set(k,next); else row.delete(k);
      }
    }
  }

  const basic=new Map();
  for(const mask of selections) {
    const rows=window.concat(remaining.filter((_,i)=>(mask>>i)&1));
    const cols=window.concat(remaining.filter((_,i)=>!((mask>>i)&1)));
    const polynomial=new Map();
    for(const corner of indices(128)) {
      const atCorner=determinant(rows.map(i=>cols.map(j=>i===j?roots[(corner>>i)&1]:adjacent(i,j))));
      if(atCorner && (size(corner)<3||size(corner)>4)) throw Error('spectral evaluation');
      if(atCorner) polynomial.set(exponents[corner],atCorner);
    }
    insertRow(basic,polynomial);
  }
  if(basic.size!==42) throw Error('wrong determinant row rank');

  const full=new Map(),target=new Set();
  for(const shift of exponents) {
    for(const [mask,exponent] of exponents.entries()) {
      if(size(mask)===3||size(mask)===4) target.add(shift+exponent);
    }
    for(const base of basic.values()) {
      insertRow(full,new Map(Array.from(base,([i,c])=>[i+shift,c])));
    }
  }
  if(target.size!==1989 || full.size!==target.size) throw Error('incomplete multihomogeneous span');

  // Both Galois embeddings are tested on each principal four-set. Column
  // independence of a principal block suffices for surjective evaluation.
  let projectionMinors=0;
  for(const mu of roots) for(const mask of indices(1<<17)) {
    if(size(mask)!==4) continue;
    const I=vertices.filter(i=>(mask>>i)&1);
    const minor=I.map(i=>I.map(j=>mod(17*(adjacent(i,j)+(i===j?mu:0))-(8+mu))));
    if(!determinant(minor)) throw Error('singular four-site spectral projection');
    projectionMinors++;
  }
  return {prime,roots,sevenSet:window,complementaryPartitions:selections.length,
    evaluatedCornerDeterminants:selections.length*128,baseRowRank:basic.size,
    squareFreeMultipliers:exponents.length,multihomogeneousMonomials:target.size,
    fullRowRank:full.size,fourSiteProjectionMinors:projectionMinors};
}

function run() {
  return {graph:'Paley(17)',reductions:[101,103].map(verifySevenPointRows)};
}
console.log(JSON.stringify(run(),null,2));
