'use strict';

// Width 4096 contains every positive cofactor covered by the statement.
// The first walk squares the base modulo 2^(w+2). The independent walk
// propagates K modulo 2^w by K_next = 4*K^2 - 6*K + 3.
function twoAdicEnvelope(b,width){
const mod=1n<<BigInt(width+2),cut=1n<<BigInt(width);let x=b%mod,index=0,max=0,witness=null;
let terminalMin=width,terminalAt=null;const hist={};
while(true){const K=(x+3n)/4n;if((x+3n)%4n||!(K&1n))throw Error('integrality/parity');
const L=(cut-K%cut)%cut,bits=L.toString(2).padStart(width,'0');let zeros=0,local=1,localM=1,minSet=0;
for(let j=0;j<width;j++){if(bits[width-1-j]==='1'){zeros=0;minSet=j}else zeros++;
if(zeros+1>local){local=zeros+1;localM=j+1}}
if(local>max){max=local;witness={index,m:localM,lowResidueBits:localM-local+1}}
if(minSet<terminalMin){terminalMin=minSet;terminalAt=index}hist[local]=(hist[local]||0)+1;
if(x===1n)break;x=x*x%mod;index++;if(index>width+2)throw Error('terminal not reached')}
return{base:String(b),width,excess:max,witness,terminalIndex:index,lastColumnMinimumFloorLog:terminalMin,lastColumnMinIndex:terminalAt,hist}}


function recurrenceCertificate(base,width){
  const w=BigInt(width), modulus=1n<<w, mask=modulus-1n;
  let k=((base+3n)/4n)&mask, best=1, until=0, minTop=width;
  for (;until<=width+1;until++){
    const complement=(-k)&mask;
    if ((complement&1n)!==1n) throw Error("nonodd complement");
    const bits=complement.toString(2), extended=bits.padStart(width,"0");
    const longest=(extended.match(/0+/g)||[]).reduce((m,x)=>Math.max(m,x.length),0);
    best=Math.max(best,1+longest);
    minTop=Math.min(minTop,bits.length-1);
    if(k===1n) return {base:String(base),excess:best,lastColumnMinimumFloorLog:minTop,terminalIndex:until,width};
    k=(4n*k*k-6n*k+3n)&mask;
  }
  throw Error("no terminal point");
}

const expected = [
  {
    "base": "1238926361552897",
    "excess": 22,
    "lastColumnMinimumFloorLog": 4085,
    "terminalIndex": 4087,
    "width": 4096
  },
  {
    "base": "93461639715357977769163558199606896584051237541638188580280321",
    "excess": 26,
    "lastColumnMinimumFloorLog": 4081,
    "terminalIndex": 4087,
    "width": 4096
  },
  {
    "base": "10321",
    "excess": 23,
    "lastColumnMinimumFloorLog": 4085,
    "terminalIndex": 4094,
    "width": 4096
  }
];
for (const row of expected) {
  const primary = twoAdicEnvelope(BigInt(row.base), row.width);
  const independent = recurrenceCertificate(BigInt(row.base), row.width);
  for (const key of Object.keys(row)) {
    if (primary[key] !== row[key] || independent[key] !== row[key]) {
      throw Error('mismatch in '+row.base+' '+key);
    }
  }
  const { index, m, lowResidueBits } = primary.witness;
  const power = 1n << BigInt(row.width);
  let x = BigInt(row.base) % (power * 4n);
  for (let i = 0; i < index; ++i) x = x*x % (power * 4n);
  const k = (x + 3n) / 4n;
  const mPower = 1n << BigInt(m);
  const d = (-k) & (mPower - 1n);
  if (d <= 0n || d.toString(2).length !== lowResidueBits ||
      (k+d) % mPower !== 0n || m - lowResidueBits + 1 !== row.excess) {
    throw Error('sharpness witness failed');
  }
  console.log(JSON.stringify({ ...independent, witness:primary.witness }));
}
