// Independent positive-characteristic check of the odd-root counts used in the proof.
const prime = 251;
const mod = z => ((z % prime) + prime) % prime;
function trim(a) { while (a.length && !a.at(-1)) a.pop(); return a; }
function add(a,b) {
  return trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>mod((a[i]??0)+(b[i]??0))));
}
function scale(a,n) { return trim(a.map(v=>mod(v*n))); }
function multiply(a,b) {
  if (!a.length || !b.length) return [];
  const out=Array(a.length+b.length-1).fill(0);
  for (let i=0;i<a.length;i++) for (let j=0;j<b.length;j++) out[i+j]=mod(out[i+j]+a[i]*b[j]);
  return trim(out);
}
function inverse(v) {
  for (let i=1;i<prime;i++) if (mod(i*v)===1) return i;
  throw Error('missing inverse');
}
function divide(a,b) {
  const rem=a.slice(), q=Array(Math.max(0,a.length-b.length+1)).fill(0);
  const leadInverse=inverse(b.at(-1));
  while (rem.length>=b.length) {
    const k=rem.length-b.length, c=mod(rem.at(-1)*leadInverse);
    q[k]=c;
    for (let i=0;i<b.length;i++) rem[i+k]=mod(rem[i+k]-c*b[i]);
    trim(rem);
  }
  return [trim(q),rem];
}
function gcd(a,b) {
  while (b.length) [a,b]=[b,divide(a,b)[1]];
  return a.length?scale(a,inverse(a.at(-1))):[];
}
const t=[0,1], a=[prime-1,1], b=[0,4], c=[prime-1,1,8,16];
const D=multiply(a,c), U=[prime-3,prime-8,16], H=[prime-1,prime-1,4];
const V=add(multiply(H,U),[2,prime-8]), invFour=inverse(4);
const rows=[];
for (let seed=0;seed<2;seed++) for (const direction of [-1,1]) {
  let y=seed?[prime-1,2]:[1], z=seed?[1,2,8]:[1,4];
  for (let step=0;step<=5;step++) {
    const [x,rem]=divide(add(multiply(t,multiply(y,y)),[prime-1]),a);
    if (rem.length) throw Error('input denominator');
    const n=add([1],multiply(b,x));
    if (x.length-1<=29 && (step>0 || direction===1)) {
      const derivative=trim(n.slice(1).map((v,i)=>mod(v*(i+1))));
      if (gcd(n,derivative).length!==1) throw Error('squarefree failure');
      rows.push([seed,step*direction,x.length-1,n.length-1]);
    }
    [y,z]=[
      scale(add(multiply(V,y),scale(multiply(a,multiply(U,z)),direction)),invFour),
      scale(add(multiply(V,z),scale(multiply(c,multiply(U,y)),direction)),invFour)
    ];
  }
}
if (rows.length!==15) throw Error('incorrect number of bounded cases');
for (let value=-5n;value<=8n;value++) {
  const a=value-1n, c=value*(4n*value+1n)**2n-1n;
  const u=16n*value**2n-8n*value-3n;
  const v=(4n*value**2n-value-1n)*u-8n*value+2n;
  if (v*v-a*c*u*u!==16n) throw Error('unit identity');
  for (const [y,z] of [[1n,4n*value+1n],[2n*value-1n,8n*value**2n+2n*value+1n]]) {
    if (c*y*y-a*z*z!==8n*value*(2n*value+1n)) throw Error('seed identity');
  }
}
console.log(JSON.stringify(rows));
