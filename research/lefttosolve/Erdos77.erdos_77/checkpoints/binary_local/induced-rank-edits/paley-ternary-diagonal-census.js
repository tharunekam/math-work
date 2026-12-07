function ternaryDiagonalCensus(binaryRows, minor) {
  const n = 17, binaryMask = (1 << n) - 1, powers = [1];
  for (let j=0; j<n; j++) powers.push(3*powers[j]);
  const size=powers[n], seen=new Uint8Array(Math.ceil(size/8));
  const squares=[1,2,4,8,9,13,15,16];
  const actions=squares.flatMap(a=>Array.from({length:n},(_,b)=>
    Array.from({length:n},(_,j)=>(a*j+b)%n)));
  for(const p of actions) {
    if(new Set(p).size!==n)throw Error('Bad permutation');
    for(let i=0;i<n;i++)for(let j=0;j<n;j++)
      if(((binaryRows[i]>>>j)&1)!==((binaryRows[p[i]]>>>p[j])&1))throw Error('Bad automorphism');
  }
  const burnsideSum = actions.reduce((sum, p) => {
    const visited = Array(n).fill(false);
    let cycles = 0;
    for (let i=0; i<n; i++) if (!visited[i]) {
      cycles++;
      for (let j=i; !visited[j]; j=p[j]) visited[j]=true;
    }
    return sum + powers[cycles];
  }, 0);
  const burnsideOrbits = burnsideSum/actions.length;

  // A different computation splits off the fixed integral unit minor and
  // performs ordinary scalar Gaussian elimination only on its Schur complement.
  const U=minor.rows, W=minor.cols, Q=minor.integral_inverse, x=minor.omitted[0];
  const tailRows=W.concat(x), tailCols=U.concat(x);
  const residualTable=tailRows.map(i=>tailCols.map(j=>Array.from({length:3},(_,di)=>
    Array.from({length:3},(_,dj)=>Array.from({length:3},(_,dx)=>{
      const A=(a,b)=>a!==b?((binaryRows[a]>>>b)&1):a===x?dx:a===i?di:dj;
      let z=A(i,j);
      for(let g=0;g<8;g++)for(let h=0;h<8;h++)z-=A(i,W[g])*Q[g][h]*A(U[h],j);
      return (z%3+3)%3;
    })))));
  function schurRank(d) {
    const a=tailRows.map((i,r)=>tailCols.map((j,c)=>residualTable[r][c][d[i]][d[j]][d[x]]));
    let rank=0;
    for(let j=0;j<9;j++) {
      let p=rank;while(p<9&&!a[p][j])p++;
      if(p===9)continue;
      [a[p],a[rank]]=[a[rank],a[p]];
      for(let i=rank+1;i<9;i++) {
        const sub=a[i][j]*a[rank][j]%3;
        if(!sub)continue;
        for(let c=j;c<9;c++)a[i][c]=(a[i][c]+(3-sub)*a[rank][c])%3;
      }
      rank++;
    }
    return rank+8;
  }
  const tables=[];
  for(let start=0;start<n;start+=5){
    const width=Math.min(5,n-start),table=[];
    for(let code=0;code<powers[width];code++) {
      const row=new Uint32Array(actions.length);
      let digit=code;
      for(let j=0;j<width;j++){
        const v=digit%3;digit=Math.floor(digit/3);
        for(let h=0;h<actions.length;h++)row[h]+=v*powers[actions[h][start+j]];
      }table.push(row);
    }tables.push(table);
  }

  // A ternary row uses distinct bit sets for its 1 and 2 entries.
  function rank(d) {
    const ones=binaryRows.slice(),twos=Array(n).fill(0);
    for(let i=0;i<n;i++) {
      if(d[i]===1)ones[i]|=1<<i;
      if(d[i]===2)twos[i]|=1<<i;
    }
    let r=0;
    for(let j=0;j<n;j++){
      const bit=1<<j;let h=r;
      while(h<n&&!((ones[h]|twos[h])&bit))h++;
      if(h===n)continue;
      [ones[r],ones[h]]=[ones[h],ones[r]];
      [twos[r],twos[h]]=[twos[h],twos[r]];
      if(twos[r]&bit)[ones[r],twos[r]]=[twos[r],ones[r]];
      const zeroPivot=binaryMask^(ones[r]|twos[r]);
      for(let i=r+1;i<n;i++){
        const a=ones[i], b=twos[i];if(!((a|b)&bit))continue;
        const c=(a&bit)?twos[r]:ones[r], e=(a&bit)?ones[r]:twos[r];
        const zeroRow=binaryMask^(a|b);
        ones[i]=(a&zeroPivot)|(zeroRow&c)|(b&e);
        twos[i]=(b&zeroPivot)|(zeroRow&e)|(a&c);
      }r++;
    }return r;
  }

  const histogram=Array(n+1).fill(0), orbitsByRank=Array(n+1).fill(0);
  const examples=Array(n+1).fill(null);let total=0,orbits=0;
  for(let v=0;v<size;v++) {
    if(seen[v>>>3]&(1<<(v&7)))continue;
    let a=v;const digits=[];
    for(let i=0;i<n;i++){digits.push(a%3);a=Math.floor(a/3);}
    const r=rank(digits);if(r!==schurRank(digits))throw Error("Independent rank disagreement");orbits++;orbitsByRank[r]++;
    if(examples[r]===null)examples[r]=digits;
    let code=v;const chunk=[];
    for(let k=0;k<4;k++){chunk.push(tables[k][code%243]);code=Math.floor(code/243);}
    let orbitSize=0;
    for(let h=0;h<actions.length;h++){
      const z=chunk[0][h]+chunk[1][h]+chunk[2][h]+chunk[3][h], flag=1<<(z&7),index=z>>>3;
      if(!(seen[index]&flag)){seen[index]|=flag;orbitSize++;}
    }
    if(orbitSize===0||actions.length%orbitSize)throw Error('Incomplete orbit');
    total+=orbitSize;histogram[r]+=orbitSize;
  }
  if(total!==size||orbits!==burnsideOrbits)throw Error('Incomplete census');
  return {field:3,vertices:n,diagonals:size,affine_automorphisms:actions.length,
    orbits,burnside_orbits:burnsideOrbits,dual_rank_checks:orbits,rank_histogram:histogram,orbit_histogram:orbitsByRank,
    first_example_by_rank:examples,minimum_rank:histogram.findIndex(x=>x!==0)};
}

const base = require('./paley_unimodular_census.json');
console.log(JSON.stringify(ternaryDiagonalCensus(base.binary_rows, base.punctured_eight), null, 2));
