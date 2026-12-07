"use strict";

function makeChordSubset(H){
  function gcd(a,b){a=a<0n?-a:a;b=b<0n?-b:b;while(b){let c=a%b;a=b;b=c}return a}
  const order=(a,b)=>a<b?-1:a>b?1:0;
  const lookup=new Map(),seeds=new Map(),rows=new Map();
  for(let n=-H;n<=H;n++)if(n)lookup.set(n**3,n);
  for(let a=-H;a<=H;a++)if(a)for(let b=a;b<=H;b++)if(b)for(let c=b;c<=H;c++)if(c){
    const d=lookup.get(-(a**3+b**3+c**3));
    if(d===undefined||d<c)continue;
    let A=[a,b,c,d].map(BigInt);
    if(A.some(v=>A.includes(-v))||A.reduce(gcd,0n)!==1n)continue;
    const B=A.map(x=>-x).sort(order);if(B.join(",")<A.join(","))A=B;
    seeds.set(A.join(","),A);
  }
  function add(z){
    if(z.some(t=>t===0n))return false;
    let positive=z.filter(v=>v>0n).length;if(positive===1)z=z.map(v=>-v);
    else if(positive!==3)return false;
    const C=z.filter(t=>t>0n).sort(order),D=-z.find(t=>t<0n);
    if(C[0]===C[1]||C[1]===C[2])return false;
    const group=[...C,D],factor=group.reduce(gcd,0n),s=group.map(t=>t/factor);
    if(s[0]**3n+s[1]**3n+s[2]**3n!==s[3]**3n)throw Error("surface");
    rows.set(s.join(","),s);return true;
  }
  const points=[...seeds.values()];
  const permutations=[];
  function makePrefix(q,left){if(!left.length){permutations.push(q);return}
    for(const i of left)makePrefix(q.concat(i),left.filter(j=>j!==i));}
  makePrefix([],[0,1,2,3]);
  let nChords=0,nNonzero=0,nPositive=0;
  for(let i=0;i<points.length;i++)for(let j=i;j<points.length;j++)for(const perm of permutations){
    nChords++;let p=points[i],q=perm.map(k=>points[j][k]),a=0n,b=0n;
    for(let k=0;k<4;k++){a+=p[k]*p[k]*q[k];b+=q[k]*q[k]*p[k]}
    if(a===0n||b===0n)continue;
    nNonzero++;if(add(p.map((v,k)=>b*v-a*q[k])))nPositive++;
  }
  return {points,rows:[...rows.values()].sort((a,b)=>{for(let k of [3,0,1,2]){let t=order(a[k],b[k]);if(t)return t}return 0}),nChords,nNonzero,nPositive};
}

function root3(n) {
  if(n<2n)return n;
  let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));
  for(;;){const y=(2n*x+n/(x*x))/3n;if(y>=x)return x;x=y}
}
function replay(cap){
  const pool=makeChordSubset(cap);
  const rows=pool.rows, cubes=rows.map(row=>row.map(v=>v**3n));
  const orders=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
  let pairArrangements=0,diagonalArrangements=0,complete=0,cyclicControls=0,firstCube=0,twoCubes=0;
  const solutions=[];
  for(let i=0;i<rows.length;i++)for(let j=i;j<rows.length;j++){
    const a=cubes[i],b=cubes[j],squareHeight=a[3]*b[3];
    for(const perm of orders){
      if(i===j)diagonalArrangements++;else pairArrangements++;
      const tail=[];
      for(let k=0;k<3;k++){
        const n=squareHeight-a[k]*b[3]-b[perm[k]]*a[3];
        if(n<=0n)break;
        const r=root3(n);if(r**3n!==n)break;
        tail.push(r);
      }
      if(i!==j&&tail.length>=1)firstCube++;
      if(i!==j&&tail.length>=2)twoCubes++;
      if(tail.length!==3)continue;
      complete++;
      if(tail.reduce((s,t)=>s+t**3n,0n)!==squareHeight)throw Error("third row");
      if(i===j&&perm.every((entry,k)=>entry!==k))cyclicControls++;
      const roots=rows[i].slice(0,3).map(x=>x*rows[j][3])
        .concat(perm.map(k=>rows[j][k]*rows[i][3]),tail);
      if(new Set(roots.map(String)).size===9)
        solutions.push({i,j,order:perm,denominator:String(rows[i][3]*rows[j][3]),roots:roots.map(String)});
    }
  }
  if(cyclicControls!==2*rows.length)throw Error("lost cyclic controls");
  return {cap,orbits:pool.points.length,chordAttempts:pool.nChords,
    nondegenerateChords:pool.nNonzero,positivePresentations:pool.nPositive,
    distinctPositiveRows:rows.length,rowsAboveSeedHeight:rows.filter(row=>row[3]>BigInt(cap)).length,
    maximumHeight:String(rows[rows.length-1][3]),pairArrangements,diagonalArrangements,
    firstCube,twoCubes,complete,cyclicControls,solutions};
}

console.log(JSON.stringify(replay(40),null,2));
