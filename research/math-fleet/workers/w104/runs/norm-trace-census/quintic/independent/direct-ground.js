const moduli = {2:7,4:19,6:67,10:1033,12:4105,14:16417,18:262153,20:1048585};
const fields = new Map();
function makeField(degree) {
  if (fields.has(degree)) return fields.get(degree);
  const size=2**degree,n=size-1,modulus=moduli[degree];
  if (!modulus) throw Error("unsupported certificate field");
  function multiply(x,y) {
    let out=0;
    while(y) {
      if(y&1) out^=x;
      x<<=1; if(x&size) x^=modulus;
      y>>>=1;
    }
    return out;
  }
  const exp=new Uint32Array(n),log=new Uint32Array(size);
  let primitive;
  for(let c=2;c<size;c++) {
    let x=1, used=0;
    do {
      exp[used]=x;log[x]=used;used++;
      x=multiply(x,c);
    } while(x!==1 && x!==0 && used<n);
    if(used===n && x===1) {primitive=c;break;}
  }
  if(!primitive) throw Error("the stated binary quotient has no full multiplicative cycle");
  function pow(x,k) {return x===0?(k?0:1):exp[(log[x]*k)%n];}
  const field={degree,size,n,modulus,primitive,exp,pow};
  fields.set(degree,field);
  return field;
}
function gcd(x,y) {while(y)[x,y]=[y,x%y];return x;}
function census(m,h,j) {
  const degree=2*m*h,F=makeField(degree),Q=2**m,q=Q**h;
  const adjust=(q-1-((Q**j+1)%(q-1)))%(q-1);
  const d=1+(q+1)*((adjust*(q/2))%(q-1));
  if((d-1)%(q+1)!==0 || (d+Q**j)%(q-1)!==0)throw Error("wrong CRT residue");
  const counts=new Uint32Array(F.size);
  let max=0,y=0;
  for(let x=0;x<F.size;x++) {
    const v=F.pow(x,d)^F.pow(x^1,d);
    const c=++counts[v];
    if(c>max) {max=c;y=v;}
  }
  const roots=[];
  for(let x=0;x<F.size;x++)if((F.pow(x,d)^F.pow(x^1,d))===y)roots.push(x);
  const groundCounts={0:0,2:0,4:0};
  for(let i=-1;i<q-1;i++) {
    const v=i===-1?0:F.exp[i*(q+1)], count=counts[v];
    if(!(count in groundCounts))throw Error("unexpected ground fibre size");
    groundCounts[count]++;
  }
  const steps=gcd(h,j),Q0=Q**steps,H=h/steps;
  const sign=(m*steps)%2===0 || H%8===1 || H%8===7 ? 1 : -1;
  const S=sign*Q0**((H+1)/2);
  const expected={0:(q-S)/4+1,2:(q+S)/2-2,4:(q-S)/4+1};
  if(JSON.stringify(expected)!==JSON.stringify(groundCounts))throw Error("ground formula mismatch");
  return {m,Q,h,j,degree,modulus:F.modulus,primitive:F.primitive,d,S,groundCounts,maximum:max,y,roots};
}
const cases=[[1,1],[2,1],[3,1],[1,3],[1,5],[1,7],[1,9],[2,3],[2,5],[3,3]];
function run() {
  const rows=[];
  for(const [m,h] of cases) for(let j=0;j<h;j++) rows.push(census(m,h,j));
  return rows;
}
if(typeof require!=="undefined" && require.main===module) {
  const rows=run(), expected=require("./ground-results.json").rows;
  if(JSON.stringify(rows)!==JSON.stringify(expected))throw Error("archived physical rows differ");
  console.log(JSON.stringify({verified:true,numberOfOriginalFieldScans:rows.length},null,2));
}