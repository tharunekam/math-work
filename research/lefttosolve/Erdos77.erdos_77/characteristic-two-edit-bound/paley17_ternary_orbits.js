'use strict';
// The affine orbit and ternary bit-row enumeration is adapted from W16's original
// paley_ternary_diagonal_census.js at commit 13ff375d26709ba8ee92c6c9354f9c6a834b3829.
// This replay adds the tangent ranks and the first obstructed Schur residue.
function optimalOrbits(binaryRows) {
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
  const examples=Array(n+1).fill(null), optimum=[];let total=0,orbits=0;
  for(let v=0;v<size;v++) {
    if(seen[v>>>3]&(1<<(v&7)))continue;
    let a=v;const digits=[];
    for(let i=0;i<n;i++){digits.push(a%3);a=Math.floor(a/3);}
    const r=rank(digits);orbits++;orbitsByRank[r]++;
    if(examples[r]===null)examples[r]=digits;
    let code=v;const chunk=[];
    for(let k=0;k<4;k++){chunk.push(tables[k][code%243]);code=Math.floor(code/243);}
    let orbitSize=0;
    for(let h=0;h<actions.length;h++){
      const z=chunk[0][h]+chunk[1][h]+chunk[2][h]+chunk[3][h], flag=1<<(z&7),index=z>>>3;
      if(!(seen[index]&flag)){seen[index]|=flag;orbitSize++;}
    }
    if(orbitSize===0||actions.length%orbitSize)throw Error('Incomplete orbit');
    total+=orbitSize;histogram[r]+=orbitSize; if(r===13) optimum.push({digits,orbitSize});
  }
  if(total!==size||orbits!==burnsideOrbits)throw Error('Incomplete census');
  return {optimum,field:3,vertices:n,diagonals:size,affine_automorphisms:actions.length,
    orbits,burnside_orbits:burnsideOrbits,bit_rank_checks:orbits,rank_histogram:histogram,orbit_histogram:orbitsByRank,
    first_example_by_rank:examples,minimum_rank:histogram.findIndex(x=>x!==0)};
}


function rk(A,p){let a=A.map(r=>r.map(c=>(c%p+p)%p)),m=a.length,n=a[0]?.length||0,r=0,ps=[];for(let j=0;j<n;j++){let i=r;while(i<m&&!a[i][j])i++;if(i===m)continue;[a[r],a[i]]=[a[i],a[r]];let inv=1;while(a[r][j]*inv%p!==1)inv++;a[r]=a[r].map(x=>x*inv%p);for(let l=0;l<m;l++)if(l!==r&&a[l][j]){let q=a[l][j];a[l]=a[l].map((x,t)=>(x-q*a[r][t]+p*p)%p);}ps.push(j);r++;}const K=[];for(let j=0;j<n;j++)if(!ps.includes(j)){let v=Array(n).fill(0);v[j]=1;ps.forEach((c,i)=>v[c]=(p-a[i][j])%p);K.push(v);}return {r,ps,K};}
'use strict';
function data(d,perm) {
  const n=17, size=13, firstDiagonal=perm.map(i=>d[i]);
  const residues = new Set(Array.from({length:8},(_,i)=>(i+1)**2%17));
  const adj=(i,j)=>residues.has((perm[i]-perm[j]+17)%17) ? 1n : 0n;
  const seq=n=>Array.from({length:n},(_,i)=>i);
  const mod=(a,m)=>(a%m+m)%m;
  const inv=(a,m)=>{let r=m,s=mod(a,m),v=0n,w=1n;while(s){const q=r/s;[r,s]=[s,r-q*s];[v,w]=[w,v-q*w];}if(r!==1n)throw Error('nonunit');return mod(v,m);};
  const inverse=(a,m)=>{
    const n=a.length,b=a.map((row,i)=>row.concat(seq(n).map(j=>BigInt(i===j))));
    for(let j=0;j<n;j++){
      const pivot=b.findIndex((row,i)=>i>=j&&mod(row[j],3n)!==0n);
      if(pivot<0)throw Error('singular unit minor');
      [b[j],b[pivot]]=[b[pivot],b[j]];const scale=inv(b[j][j],m);
      b[j]=b[j].map(t=>mod(t*scale,m));
      for(let i=0;i<n;i++)if(i!==j){const t=b[i][j];b[i]=b[i].map((x,k)=>mod(x-t*b[j][k],m));}
    }
    return b.map(r=>r.slice(n));
  };
  const dot=(a,b)=>a.reduce((v,x,i)=>v+x*b[i],0n);
  const schur=(diag,m)=>{
    const a=seq(n).map(i=>seq(n).map(j=>i===j?diag[i]:adj(i,j)));
    const P=seq(size).map(i=>a[i].slice(0,size)), Q=inverse(P,m), z=[];
    for(let j=size;j<n;j++)z.push(Q.map(row=>mod(dot(row,a[j].slice(0,size)),m)));
    const S=z.map((_,i)=>z.map((col,j)=>mod(a[size+i][size+j]-dot(a[size+i].slice(0,size),col),m)));
    const K=z.map((col,i)=>col.map(x=>mod(-x,m)).concat(seq(n-size).map(j=>BigInt(i===j))));
    for(let j=0;j<n-size;j++)for(let i=0;i<n;i++)if(mod(dot(a[i],K[j]),m)!==(i<size?0n:S[i-size][j]))throw Error('Schur identity');
    return {S,K};
  };
  const flat=S=>S.flatMap((row,i)=>row.slice(i));
  let diag=firstDiagonal.map(BigInt), q=3n;
  const {K,S}=schur(diag,q);if(flat(S).some(x=>x!==0n))throw Error('rank 13 fails modulo three');
  const phi=K.flatMap((v,i)=>K.slice(i).map(w=>v.map((x,t)=>mod(x*w[t],3n))));
return {K:K.map(q=>q.map(Number)),phi:phi.map(q=>q.map(Number)),s:flat(schur(diag,9n).S).map(x=>Number(x/3n))};}
function census() {
 const residues = new Set(Array.from({length:8},(_,i)=>(i+1)**2%17));
 const idx=Array.from({length:17},(_,i)=>i);
 const rows=idx.map(i=>idx.reduce((a,j)=>a+(residues.has((j-i+17)%17)?2**j:0),0));
 const e=optimalOrbits(rows), classes=[], counts={smooth:0,obstructed:0};
 for(const {digits,orbitSize} of e.optimum){
   const mat=rows.map((row,i)=>idx.map(j=>i===j?digits[i]:(row>>j)&1));
   const {r,ps}=rk(mat,3);if(r!==13)throw Error('failed independent ordinary rank');
   const perm=ps.concat(idx.filter(i=>!ps.includes(i))), info=data(digits,perm);
   const tangentRank=rk(info.phi,3).r;
   const augmentedRank=rk(info.phi.map((v,i)=>v.concat(info.s[i])),3).r;
   if(tangentRank===10) counts.smooth+=orbitSize;
   else if(tangentRank===9&&augmentedRank===10) counts.obstructed+=orbitSize;
   else throw Error('new singular case');
   classes.push({diagonal:digits,orbitSize,pivotIndices:ps,tangentRank,augmentedRank,
      ...(tangentRank===10?{}:{schurResidueAtNine:info.s})});
 }
 if(e.orbits!==952095||e.diagonals!==129140163||e.minimum_rank!==13||e.orbit_histogram[13]!==36||
    counts.smooth!==4148||counts.obstructed!==68)throw Error('coverage mismatch');
 return {graph:'P(17)',prime:3,orbits:e.orbits,labelled:e.diagonals,rankHistogram:e.rank_histogram,
  rankOrbitHistogram:e.orbit_histogram,counts,classes,optimalDiagonalsAt3:4216,
  optimalDiagonalsAt9:counts.smooth*3**7,atPowerHGeTwo:'4148*3^(7*(h-1))'};
}
console.log(JSON.stringify(census(),null,2));
