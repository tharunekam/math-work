// Exhaustive finite-field regression of coordinate budget, not a Lean proof.
function verify() {
  let matrices=0, subsets=0, nonzero=0, strict=0;
  const rank = (cols,p) => {
    if(!cols.length) return 0;
    const a=[cols.map(c=>c[0]),cols.map(c=>c[1])];
    let k=0;
    for(let j=0;j<cols.length&&k<2;j++){
      let i=k;while(i<2&&!a[i][j])i++;
      if(i===2)continue;
      [a[i],a[k]]=[a[k],a[i]];
      let inv=1;while(a[k][j]*inv%p!==1)inv++;
      for(let l=j;l<cols.length;l++)a[k][l]=a[k][l]*inv%p;
      for(let i=k+1;i<2;i++){const t=a[i][j];for(let l=j;l<cols.length;l++)a[i][l]=(a[i][l]-t*a[k][l]+p*p)%p;}
      k++;
    }
    return k;
  };
  for(const p of [2,3,5])for(let z=0;z<p**6;z++){
    let t=z;const cols=Array.from({length:3},()=>{const a=t%p;t=Math.floor(t/p);const b=t%p;t=Math.floor(t/p);return [a,b];});
    const basis=[];let pivots=0;
    for(let j=0;j<3;j++){if(rank([...basis,cols[j]],p)>basis.length)basis.push(cols[j]);else pivots|=1<<j;}
    const h=3-rank(cols,p);if(h!==3-basis.length)throw Error("basis rank");
    for(let mask=0;mask<8;mask++){
      const ids=[0,1,2].filter(j=>mask&(1<<j));
      const delta=ids.length-rank(ids.map(j=>cols[j]),p);
      const budget=ids.filter(j=>pivots&(1<<j)).length;
      if(delta>budget)throw Error("coordinate budget");
      if(delta>0)nonzero++;
      if(delta<budget)strict++;
      subsets++;
    }
    matrices++;
  }
  return {matrices,subsets,nonzero,strict};
}
console.log(JSON.stringify(verify()));
