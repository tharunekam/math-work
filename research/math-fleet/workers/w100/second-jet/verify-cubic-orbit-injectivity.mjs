import {pathToFileURL} from 'node:url';

export function evaluateMinors({dimension, extra, realPart, family, entries, characters, retainedMasks}) {
  const prime = 1009, d = dimension*(realPart ? 2 : 1), mod = value => (value%prime+prime)%prime;
  const array = (n, f) => Array.from({length:n}, (_,i) => f(i));
  let state = 812;
  function next() { state = state*48271%2147483647; return state%prime; }
  const signs = [1,0,-1,0], tensor = [];
  const coordinate = i => realPart ? Math.floor(i/2) : i;
  const char = x => characters ? characters[coordinate(x)] : (entries || coordinate(x) < 2 ? 0 : 1 << (coordinate(x)-2));
  for(let i=0;i<d;i++) for(let j=0;j<d;j++) for(let k=0;k<d;k++) {
    const [a,b,c] = [i,j,k].map(coordinate).sort((u,v) => u-v);
    let cubic = 0;
    if (entries) {
      cubic = entries[[a,b,c].join(',')] || 0;
    } else if (family === 'osculating') {
      if (a === 0 && ((b === 0 && c === 1) || (b === c && b >= 2))) cubic = 1;
    } else if (family === 'product') {
      if (a === 0 && b === 0 && c === 0) cubic = 3;
      if (a === 0 && b === 0 && c === 1) cubic = 2;
      if (a === 0 && b === c && b >= 1) cubic = 1;
    } else throw new Error('Unknown family');
    const coeff = cubic * (realPart ? signs[(i%2+j%2+k%2)%4] : 1);
    if(coeff) tensor.push([i,j,k,coeff]);
  }
  function leftProduct(x) {
    const result = array(d, () => new Int32Array(d));
    for(const [o,i,j,c] of tensor) result[o][j] = mod(result[o][j]+c*x[i]);
    return result;
  }
  const perms=(i,j,k) => [...new Map([[i,j,k],[i,k,j],[j,i,k],[j,k,i],[k,i,j],[k,j,i]].map(t => [t.join(','),t])).values()];
  const masks=retainedMasks || (entries ? [0] : array(extra+1,i=>(1<<i)-1));
  const columns=masks.map(()=>[]);
  for(let i=0;i<d;i++)for(let j=i;j<d;j++)for(let k=j;k<d;k++)for(let l=0;l<d;l++) {
    const index=masks.indexOf(char(i)^char(j)^char(k)^char(l));
    if(index>=0) columns[index].push([perms(i,j,k),l]);
  }
  const receipts=[];
  for(let weight=0;weight<masks.length;weight++) {
    const cols=columns[weight], n=cols.length, basis=Array(n), inverses=new Int32Array(prime);
    let det=1,rank=0,skipped=0,samples=0;
    function insert(row) {
      for(let c=0;c<n;c++){
        let a=row[c];
        if(!a) continue;
        const used=basis[c];
        if(used){
          for(let j=c+1;j<n;j++) row[j]=mod(row[j]-a*used[j]);
          continue;
        }
        if(!inverses[a]) {
          let inv=1;
          for(let j=0;j<prime-2;j++) inv=inv*a%prime;
          inverses[a]=inv;
        }
        // The selected ordinary rows arrive in evaluation order. This sign
        // moves the new pivot column in front of the still-unused smaller columns.
        let switches=0;
        for(let j=0;j<c;j++) if(!basis[j]) switches++;
        det=mod(det*a*(switches%2 ? -1 : 1));
        for(let j=c+1;j<n;j++) row[j]=row[j]*inverses[a]%prime;
        basis[c]=row; rank++; return;
      }
      skipped++;
    }
    while(rank<n && samples<5*n) {
      const x=array(d,next), c=leftProduct(x);
      const f=c.map(row=>mod(row.reduce((a,v,i)=>a+v*x[i],0)));
      const rows=array(d,()=>new Int32Array(n));
      for(let col=0;col<n;col++){
        const [triples,l]=cols[col];
        const g=new Int32Array(d), t=new Int32Array(d);
        for(const [o,i,j] of triples){
          g[o]=mod(g[o]+x[i]*x[j]);
          t[o]=mod(t[o]+x[i]*f[j]);
        }
        for(let o=0;o<d;o++){
          let cg=0;
          for(let j=0;j<d;j++) cg+=c[o][j]*g[j];
          rows[o][col]=mod((2*cg-4*t[o])*x[l]+5*g[o]*f[l]);
        }
      }
      for(const row of rows) {if(rank===n) break; insert(row);}
      samples++;
    }
    if(rank<n) throw Error('Singular sector '+JSON.stringify({extra,weight,rank,n,samples}));
    receipts.push({weight, columns:n, samples, skippedBeforeLastPivot:skipped, determinant:det});
  }
  return {family,realPart,extra,realDimension:d,sectors:receipts};
}

export function verifyCubicOrbitMinors() {
const sections = [];
for (const family of ['osculating', 'product']) {
  for (const realPart of [false,true]) {
    const lower = family === 'osculating' && !realPart ? 1 : 0;
    for (let extra = lower; extra <= 4; extra++)
      sections.push(evaluateMinors({dimension:extra+2, extra, realPart, family}));
  }
}
function singleDeterminants(dimension, realPart, cases) {
  const determinants = {};
  for (const [name,entries] of Object.entries(cases)) {
    const {sectors:[s]} = evaluateMinors({dimension,extra:0,realPart,family:name,entries});
    if(s.skippedBeforeLastPivot !== 0) throw new Error('Non-square sample for '+name);
    determinants[name] = s.determinant;
  }
  const d = dimension*(realPart ? 2 : 1), samples = d*(d+1)*(d+2)/6;
  return {prime:1009,seed:812,samples,realDimension:d,rows:d*samples,columns:d*samples,determinants};
}
const ternary = singleDeterminants(3, true, {
  triangle: {'0,1,2':1},
  cusp: {'0,0,0':1, '1,1,2':1},
  node: {'0,0,0':1, '1,1,1':1, '0,1,2':1},
  tangent: {'0,0,2':1, '0,1,1':1},
  transverse: {'0,0,0':1, '0,1,1':1, '0,2,2':1}
});
const binary = singleDeterminants(2, false, {
  obliqueRepeated:{'0,0,0':1,'0,0,1':1}, diagonal:{'0,0,0':1,'1,1,1':1}
});
const receipt={prime:1009,seed:812,sections,ternary,binary};
return receipt;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href)
  console.log(JSON.stringify(verifyCubicOrbitMinors(), null, 2));
