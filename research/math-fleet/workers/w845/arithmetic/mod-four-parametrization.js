"use strict";

const {exactProduct} = require("./global-coefficient-sat");

function mod4(value) {
  return (value % 4 + 4) % 4;
}

function parityMask(horizon) {
  const parity = Array(horizon+1).fill(0);
  parity[0] = 1;
  for (let k=1; k<=9; k++) {
    for (let n=k; n<=horizon; n++) parity[n] ^= parity[n-k];
  }
  return parity;
}

// Supply the eight arbitrary dense rows of weights 2..9 and a signed
// representative of the mandatory output parity at every degree.
function recoverFirstRow(otherRows, output) {
  const horizon = output.length-1;
  if (!Number.isSafeInteger(horizon) || horizon<1 || otherRows.length!==8) throw Error("invalid dimensions");
  const parity = parityMask(horizon);
  if (output[0]!==1 || output.some((x,i)=>Math.abs(x)!==parity[i])) throw Error("noncanonical output support");
  let q=Array(horizon+1).fill(0);
  q[0]=1;
  for (let k=2; k<=9; k++) {
    const row=otherRows[k-2];
    if (row[0]!==1 || row.length!==Math.floor(horizon/k)+1 || row.some(x=>x!==1&&x!==-1)) {
      throw Error("invalid input sign row "+k);
    }
    const next=Array(horizon+1).fill(0);
    for(let j=0;j*k<=horizon;j++) {
      for(let n=j*k;n<=horizon;n++) next[n]=mod4(next[n]+row[j]*q[n-j*k]);
    }
    q=next;
  }
  const first=[];
  for(let n=0;n<=horizon;n++){
    let residual=output[n];
    for(let i=0;i<n;i++) residual=mod4(residual-first[i]*q[n-i]);
    const residue=mod4(residual);
    if(residue!==1&&residue!==3)throw Error("required first-row coefficient is not odd");
    first.push(residue===1?1:-1);
  }
  return first;
}

function parameterCount(horizon, normalized=true) {
  if(!Number.isSafeInteger(horizon)||horizon<1)throw Error("positive horizon required");
  let bits=parityMask(horizon).slice(normalized?2:1).reduce((a,b)=>a+b,0);
  for(let k=2;k<=9;k++)bits+=Math.floor(horizon/k);
  return {bits,count:1n<<BigInt(bits)};
}

function verifyParameters(otherRows,output) {
  const first=recoverFirstRow(otherRows,output);
  const actual=exactProduct([first,...otherRows],output.length-1);
  if(actual.some((x,n)=>(x-BigInt(output[n]))%4n!==0n))throw Error("exact product disagrees modulo four");
  return {first,flat:actual.every(x=>x>=-1n&&x<=1n)};
}

module.exports={parityMask,recoverFirstRow,parameterCount,verifyParameters};
