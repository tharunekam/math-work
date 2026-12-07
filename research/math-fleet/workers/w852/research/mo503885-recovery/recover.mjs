function cyclic(n) {
  return Array.from({length:n}, (_,i)=>Array.from({length:n}, (_,j)=>(i+j)%n));
}

function dihedral(rotations) {
  const n=2*rotations;
  return Array.from({length:n}, (_,x)=>Array.from({length:n}, (_,y)=>{
    const a=x%rotations, b=y%rotations;
    const flip=Math.floor(x/rotations), other=Math.floor(y/rotations);
    return (a+(flip ? -b : b)+rotations)%rotations + rotations*(flip ^ other);
  }));
}

function groupAudit(name, table, maxDenominator) {
  const n=table.length, all=Array.from({length:n},(_,i)=>i);
  const subgroups=[];
  for(let mask=1;mask<2**n;mask+=2){
    const set=all.filter(x=>mask>>x&1);
    if(set.every(x=>set.every(y=>mask>>table[x][y]&1)))subgroups.push({mask,set});
  }
  let tested=0,admissible=0,nonzeroDefect=0,maxRatio={numerator:0,denominator:1};
  function verify(w){
    const D=w.reduce((a,b)=>a+b,0);
    const products=Array(n).fill(0);
    for(const x of all)for(const y of all)products[table[x][y]]+=w[x]*w[y];
    const defect=all.reduce((a,x)=>a+Math.abs(products[x]-D*w[x]),0);
    tested++;
    if(10*defect>D*D)return;
    admissible++;
    if(defect>0)nonzeroDefect++;
    const left=all.map(g=>all.reduce((s,x)=>s+Math.abs(w[table[g][x]]-w[x]),0));
    const right=all.map(g=>all.reduce((s,x)=>s+Math.abs(w[table[x][g]]-w[x]),0));
    const mask=left.reduce((m,d,i)=>m+(d<D ? 2**i : 0),0);
    const matches=[];
    for(const H of subgroups){
      const h=H.set.length;
      const dist=all.reduce((s,i)=>s+Math.abs(h*w[i]-((H.mask>>i&1)?D:0)),0);
      if(D*dist<=5*defect*h)matches.push(H.mask);
      if(H.mask!==mask)continue;
      if(51*D*dist>233*defect*h)throw Error("distance bound");
      if(defect>0 && D*dist*maxRatio.denominator>defect*h*maxRatio.numerator)
        maxRatio={numerator:D*dist,denominator:defect*h};
      for(const g of all)for(const d of [left[g],right[g]]){
        if(H.mask>>g&1){if(51*D*d>466*defect)throw Error("inside");}
        else if(51*D*(2*D-d)>466*defect)throw Error("outside");
      }
    }
    if(matches.length!==1||matches[0]!==mask)throw Error("uniqueness");
  }
  const w=Array(n).fill(0);
  function compose(pos,remaining){
    if(pos===n-1){w[pos]=remaining;verify(w);return;}
    for(let j=0;j<=remaining;j++){w[pos]=j;compose(pos+1,remaining-j);}
  }
  for(let d=1;d<=maxDenominator;d++)compose(0,d);
  const latticeTests=tested;
  for(const H of subgroups)for(const d of [20,25,30,50,100])for(let a=1;a<=d/5;a++)
    for(const point of all)verify(all.map(x=>(H.mask>>x&1 ? d-a:0)+(x===point?a*H.set.length:0)));
  const gcd=(x,y)=>y?gcd(y,x%y):x;
  const g=gcd(maxRatio.numerator,maxRatio.denominator);
  return {name,order:n,subgroups:subgroups.length,maxDenominator,latticeTests,mixtureTests:tested-latticeTests,tested,admissible,nonzeroDefect,
    largestObservedDistanceOverDefect:[maxRatio.numerator/g,maxRatio.denominator/g]};
}

const results=[groupAudit("C2",cyclic(2),60),groupAudit("C4",cyclic(4),30),
  groupAudit("C5",cyclic(5),18),groupAudit("S3",dihedral(3),19),groupAudit("D8",dihedral(4),12)];
console.log(JSON.stringify(results,null,2));
