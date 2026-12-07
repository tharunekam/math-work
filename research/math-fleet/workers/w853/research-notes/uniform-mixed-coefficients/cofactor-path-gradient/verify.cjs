'use strict';

function verify(weights) {
  const n = weights.length + 1;
  const band = d => BigInt(weights[d-1]);
  const cofactor = Array.from({length:n}, () => Array(n).fill(0n));
  const sigma = Array(n);
  function visit(i, used, product) {
    if (i === n) {
      for (let j=0; j<n; j++) cofactor[j][sigma[j]] += product / band(Math.abs(j-sigma[j]));
      return;
    }
    for (let j=0;j<n;j++) {
      if (i===j || (used & (1<<j))) continue;
      sigma[i]=j;
      visit(i+1,used | (1<<j),product*band(Math.abs(i-j)));
    }
  }
  visit(0,0,1n);
  let num=1n, den=1n;
  for (let d=1;d<n-1;d++) {
    const a=band(d), b=band(d+1);
    for (const [p,q] of [[a,b],[b,a]]) if (p*den>num*q) { num=p;den=q; }
  }
  let edges=0, endSums=0, strictlyControlled=0;
  for(let d=1;d<n-1;d++) {
    const L=n-d;
    let shorter=0n, longer=0n, adjacentMinima=0n;
    for(let i=0;i<L;i++) {
      const x=cofactor[i][i+d];
      shorter+=x;
      if(i+1===L)continue;
      const y=cofactor[i+1][i+d+1], z=cofactor[i][i+d+1];
      const smaller=x<y?x:y;
      if(z*den**3n>smaller*num**3n)throw Error('local cofactor comparison');
      adjacentMinima+=smaller;
      longer+=z;
      edges++;
    }
    if(BigInt(L)*adjacentMinima>BigInt(L-1)*shorter)throw Error('path minimum sum');
    if(BigInt(L)*longer*den**3n>BigInt(L-1)*shorter*num**3n)throw Error('band gradient');
    if(BigInt(L-1)*num**3n<BigInt(L)*den**3n) {
      if(longer>=shorter)throw Error('strict gradient');
      strictlyControlled++;
    }
    endSums++;
  }
  return {edges,endSums,strictlyControlled};
}

function run() {
  const rows=[];
  for(let n=3;n<=8;n++) {
    const sum={n,profiles:0,edges:0,endSums:0,strictlyControlled:0};
    for(let t=0;t<16;t++) {
      const w=Array.from({length:n-1},(_,j)=> t<4
        ? 400+(j*j+13*t*j+3*t)%23
        : 1+((t+7)*(j+2)*(j+t+1)+3*j*j)%31);
      const r=verify(w);
      sum.profiles++;
      for(const key of Object.keys(r))sum[key]+=r[key];
    }
    rows.push(sum);
  }
  return rows;
}
if(require.main===module)console.log(JSON.stringify(run(),null,2));
module.exports={verify,run};
