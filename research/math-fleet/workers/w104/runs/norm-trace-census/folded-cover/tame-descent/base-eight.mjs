import fs from 'node:fs';
import assert from 'node:assert/strict';
function checkQuadraticSubfield(p){const n=p.dimension,m=n/2,a=p.g,q=1n<<BigInt(m),Q=1n<<BigInt(a),L=q*q,mod=BigInt(p.modulus_hex),mask=L-1n;
 function mul(x,y){let t=0n;while(y){if(y&1n)t^=x;x<<=1n;if(x&L)x^=mod;y>>=1n}return t}
 function pow(x,e){let u=1n;while(e){if(e&1n)u=mul(u,x);x=mul(x,x);e>>=1n}return u}
 return p.rows.map(r=>{let d=BigInt(r.exponent),y=BigInt(r.output_hex),Y=mul(y,y),bar=pow(Y,q),P=Y^bar;if(!P)throw Error('ground target');let C=mul(mul(Y,bar),pow(mul(P,P),L-2n));if(pow(C,Q)!==C)throw Error('coefficient outside base');let v=C,tr=0n;for(let i=0;i<a;i++){tr^=v;v=mul(v,v)}if(tr!==1n)throw Error('bad relative trace');let base=d%(q-1n),shift=-1;for(let j=1;j<p.h;j++)if((q-1n)-(1n<<BigInt(a*j))===base)shift=j;if(shift<0)throw Error('ground shift');let xs=r.inputs_hex.map(BigInt);if(xs.length<6||new Set(xs).size!==xs.length||!xs.every(x=>(pow(x^1n,d)^pow(x,d))===y))throw Error('bad originals');
 return {shift,C:'0x'+C.toString(16),trace_of_Y:'0x'+P.toString(16),original_count:xs.length,output:r.output_hex}
 })}
const read=n=>JSON.parse(fs.readFileSync(new URL(n,import.meta.url),'utf8'));
const rows=read('../../quintic/original/degree80-complete-binary.json').map(checkQuadraticSubfield);assert.deepEqual(rows,read('quintic-eight-fields.json'));assert.deepEqual(rows.flat().map(x=>x.shift).sort(),[1,2,3,4]);console.log(rows);
