'use strict';

function factorial(n) {
  let f = 1n;
  for (let i=2; i<=n; i++) f *= BigInt(i);
  return f;
}
function oddPart(x) { while (x%2n===0n) x/=2n; return x; }
function valuation(x) { let r=0; while (x%2===0) { x/=2; r++; } return r; }
function moment(order, support, mask) {
  let values = Array(support.length+1).fill(1n);
  for (const e of support) {
    values = values.slice(0,-1).map((x,i) =>
      (x + (BigInt(order+i)*values[i+1] << BigInt(e))) & mask);
  }
  return values[0];
}
function baseBits(k,j,H) {
  const f=oddPart(factorial(k)), g=oddPart(factorial(j+2));
  const s=Math.min(valuation(k+1),valuation(j+3));
  if (valuation(k+1)===valuation(j+3)) throw Error('no uniqueness guarantee');
  if ((f-g)%(1n << BigInt(s+1))!==0n) return null;
  const C=[], B=[];
  for(let e=1; e<H; e++) {
    const low=(1n << BigInt(e+1))-1n, high=(1n << BigInt(e+1+s))-1n;
    const options=[];
    for(const c of [0,1]) for(const b of [0,1]) {
      const A=c?[...C,e]:C, D=b?[...B,e]:B;
      if (((moment(1,A,low)-moment(3,D,low))&low)!==0n) continue;
      if (((f*moment(k+1,A,high)-g*moment(j+3,D,high))&high)!==0n) continue;
      options.push([c,b]);
    }
    if (options.length!==1) throw Error('base lift is not unique');
    if (options[0][0]) C.push(e);
    if (options[0][1]) B.push(e);
  }
  return {C,B,s};
}
function inverse(x,mask,H) {
  let y=1n;
  for(let i=1; i<H; i*=2) y=y*(2n-x*y)&mask;
  if ((x*y&mask)!==1n) throw Error('inverse');
  return y;
}
function countBits(z) {
  let i=0;
  while(z) {z&=z-1n; i++;}
  return i;
}
function sparseTest(H,capA,capB,x,y) {
  const mask=(1n<<BigInt(H))-1n, ratio=x*inverse(y,mask,H)&mask;
  const reciprocal=y*inverse(x,mask,H)&mask;
  let nodes=0, closed=0;
  function walk(h,A,B,ca,cb) {
    nodes++;
    const bit=1n<<BigInt(h), low=bit-1n;
    if (ca===capA) {
      const b=A*ratio&mask;
      if ((b&low)===B && countBits(b)<=capB) return [A.toString(),b.toString()];
      closed++; return null;
    }
    if (cb===capB) {
      const a=B*reciprocal&mask;
      if ((a&low)===A && countBits(a)<=capA) return [a.toString(),B.toString()];
      closed++; return null;
    }
    if (h===H) return [A.toString(),B.toString()];
    if (((x*A-y*B)&bit)===0n) return walk(h+1,A,B,ca,cb) || walk(h+1,A+bit,B+bit,ca+1,cb+1);
    return walk(h+1,A+bit,B,ca+1,cb) || walk(h+1,A,B+bit,ca,cb+1);
  }
  return {witness:walk(1,1n,1n,1,1),nodes,closed};
}
function run() {
 const ledger=[[8,"empty"],[9,44],[10,48],[11,"incompatible"],[12,51],[13,56],[14,64],[15,58],[16,73],[17,74],[18,71],[19,"incompatible"],[20,77],[21,"incompatible"],[22,93],[23,"incompatible"],[24,93],[25,88],[26,99],[27,"incompatible"],[28,113],[29,104],[30,107],[31,109]], rows=[];
 for (const [k,H] of ledger) {
  const j=5, f=oddPart(factorial(k)),g=oddPart(factorial(j+2)),s=Math.min(valuation(k+1),3);
  const initial=1n<<BigInt(s+1);
  if((f-g)%initial!==0n) {
    if(H!=='incompatible')throw Error('initial mismatch');
    rows.push({k,status:'incompatible',modulus:Number(initial),residues:[Number(f%initial),Number(g%initial)]});continue;
  }
  if(H==='empty') {if(k!==8 || f!==g || valuation(k+1)===3)throw Error('empty prediction');rows.push({k,status:'empty by uniqueness'});continue;}
  if(!Number.isInteger(H))throw Error('unresolved row');
  const base=baseBits(k,j,H), mask=(1n<<BigInt(H))-1n;
  const x=moment(2,base.C,mask),y=3n*moment(4,base.B,mask)&mask;
  const at=sparseTest(H,k,j,x,y), prior=sparseTest(H-1,k,j,x,y);
  if(at.witness || !prior.witness)throw Error('precision evidence');
  rows.push({k,H,x:x.toString(),y:y.toString(),nodes:at.nodes,closed:at.closed,previousWitness:prior.witness});
 }
 return rows;
}
console.log(JSON.stringify(run(),null,2));
