// Squared distances are the five positive partial sums of consecutive gaps.
// A nine-site diameter cycle is indexed in the convex order (step two in
// the diameter cycle). The two outward rows at every pin strictly increase.
const size = 9;
const levels = 5;
const prime = 1009;
const triples = [];
const exponentIndex = [];
for (let i=0; i<levels; i++)
  for (let j=i; j<levels; j++)
    for (let k=j; k<levels; k++)
      triples.push([i,j,k]);
for (let i=0; i<levels; i++)
  for (let j=0; j<levels; j++)
    for (let k=0; k<levels; k++) {
      const sorted = [i,j,k].sort((a,b) => a-b);
      exponentIndex.push(triples.findIndex(row => row.every((v,t) => v === sorted[t])));
    }

function decode(code) {
  const digits=[];
  for (let i=0; i<size; i++) {
    digits.push(code%4);
    code=Math.floor(code/4);
  }
  return digits;
}
function encode(digits) {
  return digits.reduceRight((acc,digit) => 4*acc+digit,0);
}
function shortColour(rows,pin,offset) {
  const omission=rows[(pin%size+size)%size];
  return offset+Number(omission<=offset);
}
function reversedRows(rows) {
  const reverse=[];
  for (let i=0; i<size; i++) {
    const present=[0,1,2].map(t => shortColour(rows,-i-t-1,t));
    if (!(present[0]<present[1] && present[1]<present[2])) return undefined;
    reverse.push([0,1,2,3].find(t => !present.includes(t)));
  }
  return reverse;
}
function representatives() {
  const result=[];
  let ordered=0;
  for (let code=0; code<4**size; code++) {
    const rows=decode(code);
    const reverse=reversedRows(rows);
    if (!reverse) continue;
    ordered++;
    if (rows.every(x => x===rows[0])) continue;
    const orbit=[rows,reverse].flatMap(cycle => cycle.map((_,i) =>
      encode(cycle.slice(i).concat(cycle.slice(0,i)))));
    if (code===Math.min(...orbit)) result.push(code);
  }
  if (ordered!==19684 || result.length!==1256) throw Error('unexpected orbit inventory');
  return result;
}
function colour(rows,i,j) {
  if (i===j) return -1;
  const offset=(j-i+size)%size;
  if (offset>4) return colour(rows,j,i);
  return offset===4 ? 4 : shortColour(rows,i,offset-1);
}
const permutations=[
  [0,1,2,1],[0,2,1,-1],[1,0,2,-1],
  [1,2,0,1],[2,0,1,1],[2,1,0,-1]
];
function gramEntry(rows,anchor,i,j) {
  const a=colour(rows,anchor,i), b=colour(rows,anchor,j), c=colour(rows,i,j);
  return Array.from({length:levels},(_,k) => Number(k<=a)+Number(k<=b)-Number(k<=c));
}
// Six index entries specify two triples. Their mixed 3x3 Gram determinant
// vanishes for physical planar points, including when the triples differ.
function minor(rows,anchor,left,right) {
  const g=left.map(i => right.map(j => gramEntry(rows,anchor,i,j)));
  const output=Array(triples.length).fill(0);
  for (const [a,b,c,sign] of permutations) {
    const x=g[0][a], y=g[1][b], z=g[2][c];
    for (let i=0; i<levels; i++) if (x[i])
      for (let j=0; j<levels; j++) if (y[j])
        for (let k=0; k<levels; k++) if (z[k])
          output[exponentIndex[(i*levels+j)*levels+k]]+=sign*x[i]*y[j]*z[k];
  }
  return output;
}
function* principalRows(rows) {
  for (let a=0; a<size; a++) for (let b=a+1; b<size; b++)
    for (let c=b+1; c<size; c++) for (let d=c+1; d<size; d++)
      yield [[a,b,c,d,b,c,d],minor(rows,a,[b,c,d],[b,c,d])];
}
function* mixedRows(rows) {
  const sites=[];
  for (let i=1; i<size; i++) for (let j=i+1; j<size; j++)
    for (let k=j+1; k<size; k++) sites.push([i,j,k]);
  for (let i=0; i<sites.length; i++) for (let j=i; j<sites.length; j++)
    yield [[0,...sites[i],...sites[j]],minor(rows,0,sites[i],sites[j])];
}
const positiveMod=x => (x%prime+prime)%prime;
const inverses=[0,1];
for (let i=2;i<prime;i++) inverses.push(prime-Math.floor(prime/i)*inverses[prime%i]%prime);
function basis(input) {
  const pivots=Array(triples.length).fill(undefined);
  const selected=[];
  for (const [indices,row] of input) {
    const z=row.map(positiveMod);
    for (let j=0;j<z.length;j++) {
      if (!z[j]) continue;
      if (pivots[j]) {
        const coeff=z[j];
        for (let k=j;k<z.length;k++) z[k]=positiveMod(z[k]-coeff*pivots[j][k]);
      } else {
        const scale=inverses[z[j]];
        pivots[j]=z.map(c=>c*scale%prime);
        selected.push([indices,row]);
        break;
      }
    }
    if (selected.length===triples.length) break;
  }
  return [selected,pivots.map((p,j)=>p?j:-1).filter(j=>j>=0)];
}
function gcd(a,b) {
  a=a<0n?-a:a; b=b<0n?-b:b;
  while(b) [a,b]=[b,a%b];
  return a;
}
function exactWitness(input) {
  const [selected,columns]=basis(input);
  const r=selected.length, width=triples.length;
  const matrix=selected.map(([,row],i) =>
    row.map(BigInt).concat(Array.from({length:r},(_,j)=>BigInt(i===j))));
  let previous=1n;
  for(let h=0;h<r;h++) {
    const col=columns[h];
    const pick=matrix.findIndex((row,i)=>i>=h && row[col]!==0n);
    if(pick<0) throw Error('modular rank exceeds rational rank');
    [matrix[h],matrix[pick]]=[matrix[pick],matrix[h]];
    const pivot=matrix[h][col];
    for(let i=0;i<r;i++) {
      if(i===h) continue;
      const coefficient=matrix[i][col];
      for(let j=0;j<width+r;j++) {
        if(j===col) continue;
        const numerator=pivot*matrix[i][j]-coefficient*matrix[h][j];
        if(numerator%previous) throw Error('nonexact fraction-free elimination');
        matrix[i][j]=numerator/previous;
      }
      matrix[i][col]=0n;
    }
    previous=pivot;
  }
  const options=[];
  for(const row of matrix) {
    const poly=row.slice(0,width);
    if(!poly.some(x=>x!==0n)) continue;
    if(!(poly.every(x=>x>=0n)||poly.every(x=>x<=0n))) continue;
    const sign=poly.some(x=>x>0n)?1n:-1n;
    const divisor=row.reduce(gcd,0n);
    const weights=row.slice(width).map(x=>sign*x/divisor);
    const coefficients=poly.map(x=>sign*x/divisor);
    const used=weights.flatMap((w,i)=>w===0n?[]:[[selected[i][0],String(w)]]);
    // Independently re-sum the original integer polynomials, including all
    // columns omitted by the modular pivot search.
    for(let j=0;j<width;j++) {
      const total=weights.reduce((acc,w,i)=>acc+w*BigInt(selected[i][1][j]),0n);
      if(total!==coefficients[j]) throw Error('integer certificate failed');
    }
    options.push({terms:used,positive:coefficients.map(String)});
  }
  options.sort((a,b)=>JSON.stringify(a).length-JSON.stringify(b).length);
  return options[0];
}
function certificate(code) {
  const rows=decode(code);
  const principal=exactWitness(principalRows(rows));
  if(principal) return principal;
  const mixed=exactWitness(mixedRows(rows));
  if(!mixed) throw Error('no integer obstruction for '+code);
  return mixed;
}
module.exports={representatives,decode,colour,minor,triples,principalRows,mixedRows,basis,exactWitness,certificate};
