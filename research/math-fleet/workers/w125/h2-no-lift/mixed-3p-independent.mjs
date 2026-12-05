// Exact phase-normalized search for the mixed denominator v=s*P, with P=56598313.
// Rows are residues mod s^2 in the scale-2 square class after fixing r=1 mod P.
const BASE = 10000;
const LARGE_PRIME = 56598313;
function inverse(a, m) {
  let x = 1n, y = 0n, d = m;
  while (d) {
    const q = a / d;
    [a,d] = [d,a-q*d];
    [x,y] = [y,x-q*y];
  }
  if (a !== 1n) throw Error("nonunit");
  return (x % m + m) % m;
}
function groups(x, size) {
  const result = [];
  for (let i=0; i<size; i++) {result.push(Number(x % 10000n)); x /= 10000n;}
  if (x) throw Error("input too large");
  return result;
}
function edgeTable() {
  const table = new Uint16Array(100000);
  for (let n=0; n<100000; n++) {
    let x=n, previous=x%10, value=0, place=1;
    for (let j=0; j<4; j++) {
      x=Math.floor(x/10); const digit=x%10;
      value+=place*Math.abs(digit-previous); place*=10; previous=digit;
    }
    table[n]=value;
  }
  return table;
}
function exactCycle(modulus, r, e, periodBound) {
  let x=r, y=e%modulus;
  let previous=Number(((10n-r%10n)*(modulus%10n))%10n);
  for (let steps=1; steps<=periodBound; steps++) {
    const digit=Number(10n*x/modulus), out=e===modulus?9:Number(10n*y/modulus);
    if (Math.abs(digit-previous)!==out) return [false,steps];
    previous=digit; x=10n*x%modulus; y=10n*y%modulus;
    if (x===r && y===e%modulus) return [true,steps];
  }
  throw Error("period bound exceeded");
}
function enumerateRow(P, small, residue, direction, start, end, periodBound) {
  const p=BigInt(P), A=BigInt(small)**2n, M=A*p*p, stride=A*p;
  const initial=1n+p*((BigInt(residue)-1n)*inverse(p%A,A)%A+A)%stride;
  if (initial%p!==1n || initial%A!==BigInt(residue) || initial<0n || initial>=stride) throw Error("CRT");
  const modulus=10n**24n, ext=10n*modulus, r0=initial+BigInt(start)*stride;
  const backward=direction==="backward";
  let word, increment, remainder=0, residueIncrement=0;
  if (backward) {
    const inv=inverse(M,ext);
    word=(ext-r0*inv%ext)%ext;
    increment=(ext-stride*inv%ext)%ext;
  } else {
    word=ext*r0/M;
    increment=ext/p;
    remainder=Number((ext*r0%M)/stride);
    residueIncrement=Number(ext%p);
  }
  const w=groups(word,7), step=groups(increment,7), mm=groups(M,5), tab=edgeTable();
  let passed=0, actual=0, max=0;
  const cases=[];
  for (let k=start; k<end; k++) {
    const a=tab[w[0]+BASE*(w[1]%10)], b=tab[w[1]+BASE*(w[2]%10)];
    const c=tab[w[2]+BASE*(w[3]%10)], d=tab[w[3]+BASE*(w[4]%10)];
    const e=tab[w[4]+BASE*(w[5]%10)], f=tab[w[5]+BASE*w[6]];
    const t0=mm[0]*a;
    const t1=mm[0]*b+mm[1]*a+Math.floor(t0/BASE);
    const t2=mm[0]*c+mm[1]*b+mm[2]*a+Math.floor(t1/BASE);
    const t3=mm[0]*d+mm[1]*c+mm[2]*b+mm[3]*a+Math.floor(t2/BASE);
    const t4=mm[0]*e+mm[1]*d+mm[2]*c+mm[3]*b+mm[4]*a+Math.floor(t3/BASE);
    const t5=mm[0]*f+mm[1]*e+mm[2]*d+mm[3]*c+mm[4]*b+Math.floor(t4/BASE);
    // M < 10^20, so an error less than or equal to M forces the top limb to be zero or 9999.
    if (t5%BASE===0 || t5%BASE===9999) {
      const edgeWord=BigInt(a)+10000n*(BigInt(b)+10000n*(BigInt(c)+10000n*(BigInt(d)+10000n*(BigInt(e)+10000n*BigInt(f)))));
      const product=edgeWord*M, error=(modulus-product%modulus)%modulus;
      if (error<=M) {
        passed++;
        let x=initial+BigInt(k)*stride, y=error;
        if (!backward) {y=(product+modulus-1n)/modulus; x=10n*x%M;}
        const [ok,n]=exactCycle(M,x,y,periodBound);
        max=Math.max(n,max);
        if (ok) {actual++; cases.push([String(x),String(y),n]);}
      }
    }
    let carry=0;
    if (!backward) {remainder+=residueIncrement;if(remainder>=P){remainder-=P;carry=1;}}
    for(let i=0;i<6;i++) {const z=w[i]+step[i]+carry;carry=Number(z>=BASE);w[i]=z-carry*BASE;}
    w[6]=(w[6]+step[6]+carry)%10;
  }
  return {P,small,residue,direction,start,end,passed,actual,max,cases};
}

function main() {
  const P = LARGE_PRIME;
  const rows = [];
  for (const direction of ["forward","backward"]) {
    const control = enumerateRow(3,1,0,direction,0,3,3);
    if (control.actual !== 3) throw Error("positive control failed");
    for (const residue of [0,2,5,8]) rows.push(enumerateRow(P,3,residue,direction,0,P,P-1));
  }
  const sum = direction => rows.filter(row=>row.direction===direction).reduce((total,row)=>total+row.passed,0);
  if (rows.some(row=>row.actual!==0) || sum("forward")!==7 || sum("backward")!==4) throw Error("replay changed");
  console.log(JSON.stringify(rows, null, 2));
}
main();
