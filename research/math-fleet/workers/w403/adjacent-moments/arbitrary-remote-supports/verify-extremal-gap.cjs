// Reconstruct stationary masks with the insertion identity W_d(A+e)=W_d(A)+d 2^e W_{d+1}(A).
'use strict';
function check(precision) {
  const M = 1n << BigInt(precision + 3);
  const norm = (value, modulus = M) => (value % modulus + modulus) % modulus;
  function moment(order, mask) {
    let row = Array(mask.length + 1).fill(1n);
    for (const e of mask) {
      const next=[];
      for (let i=0; i+1<row.length; ++i) {
        next.push(norm(row[i] + ((order + BigInt(i)) * row[i+1] << BigInt(e))));
      }
      row = next;
    }
    return row[0];
  }
  const ordinary=[], exceptional=[];
  for (let e=1; e<=precision; ++e) {
    const modulus=1n << BigInt(e+1);
    if (norm(moment(2n,ordinary)+3n*moment(4n,exceptional),2n*modulus)) ordinary.push(e);
    if (norm(moment(1n,ordinary)-moment(3n,exceptional),modulus)) exceptional.push(e);
    if (norm(moment(2n,ordinary)+3n*moment(4n,exceptional),2n*modulus) ||
        norm(moment(1n,ordinary)-moment(3n,exceptional),modulus)) throw Error('mask lift');
  }
  const orientations=[];
  for (const [D,E] of [[ordinary,exceptional],[exceptional,ordinary]]) {
    function residual(g) {
      return moment(g-1n,E)-(g-1n)*moment(-1n,D)*moment(g,E);
    }
    let root=0n;
    const samples={};
    for (let n=1; n<=precision; ++n) {
      const bit=1n << BigInt(n-1);
      const roots=[root,root+bit].filter(g => norm(residual(g),2n*bit)===0n);
      if (roots.length!==1) throw Error('root lift');
      root=roots[0];
      if ([3,4,8,16,32,64,128].includes(n)) samples[n]=String(root);
    }
    orientations.push(samples);
  }
  return {precision, ordinary, exceptional, orientations};
}
if (require.main===module) process.stdout.write(JSON.stringify(check(128),null,2)+'\n');
module.exports={check};
