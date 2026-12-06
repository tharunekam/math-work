"use strict";

const fs = require("node:fs");
const path = require("node:path");

function checkShadowRow(row) {
  const bits=BigInt("0x"+row.bits), ell=row.last+1;
  const mask=(1n<<BigInt(ell))-1n;
  const marks=[];
  let scanned=bits;
  while(scanned){
    const bit=scanned&-scanned;
    marks.push(bit.toString(2).length-1);
    scanned-=bit;
  }
  if(marks[0]<1 || marks.at(-1)!==row.last || marks.length!==row.count ||
     marks.reduce((s,e)=>s+e,0)!==row.exponentSum) throw Error("mark census mismatch");
  let degree=0, total=0;
  while(degree<marks.length && total+marks[degree]<ell) total+=marks[degree++];
  const powers=Array(degree+1).fill(0n);
  for (let j=1;j<=degree;j++){
    for(const e of marks) {
      if (j*e>=ell)break;
      powers[j]+=1n<<BigInt(j*e);
    }
    powers[j]&=mask;
  }
  // Newton identities for Gamma_j = j! e_j. Only the factorial ratio is needed.
  const gamma=[1n];let ordinary=1n;
  for(let j=1;j<=degree;j++){
    let v=0n, ratio=1n;
    for(let t=1;t<=j;t++){
      v+=(t%2?1n:-1n)*ratio*powers[t]*gamma[j-t];
      ratio*=BigInt(j-t);
    }
    gamma.push(v&mask);ordinary=(ordinary+gamma[j])&mask;
  }
  if(ordinary!==(BigInt(row.base)&mask)) throw Error("Newton replay failed");
  if(row.last>=100000 || row.through<100000000)throw Error("interval gap");
  return degree;
}

function verifyAll(data) {
  if (data.maxExponent !== 100000000 || data.smallMaximum !== 100000 ||
      data.lowerExponentRange.join() !== "1,13" || data.rows.length !== 26)
    throw Error("wrong theorem range");
  const seen = new Set(), degrees = [];
  for (const row of data.rows) {
    const a=row.a, type=row.type, key=a+" "+type, M=1n<<BigInt(a);
    if (!Number.isInteger(a) || a<1 || a>13 || seen.has(key)) throw Error("invalid row");
    seen.add(key);
    const r=type==="leading-adjacent"?1:type==="terminal-adjacent"?2:0;
    if (!r) throw Error("unknown triple");
    const coeff=r===1 ? [1n+9n*M+24n*M*M,3n+36n*M+120n*M*M] :
        [1n+3n*M,9n+36n*M,24n+120n*M];
    const L=(coeff.reduce((u,v)=>u+v)-1n).toString(2).length;
    if(row.base!==String(coeff[0]) || row.cost!==L ||
       row.through!==Math.floor((row.exponentSum-L-1)/r) ||
       row.through<data.maxExponent || row.last>=data.smallMaximum) throw Error("invalid target");
    degrees.push(checkShadowRow(row));
  }
  return {checked:seen.size,largestNewtonDegree:Math.max(...degrees),
    largestBit:Math.max(...data.rows.map(x=>x.last)),
    leastUpperEndpoint:Math.min(...data.rows.map(x=>x.through))};
}

const raw = fs.readFileSync(path.join(__dirname,"triple-window-masks.json"),"utf8");
process.stdout.write(JSON.stringify(verifyAll(JSON.parse(raw)), null, 2)+"\n");
