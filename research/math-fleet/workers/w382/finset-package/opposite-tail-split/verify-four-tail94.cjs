'use strict';
const assert=require('node:assert/strict'),fs=require('node:fs'),path=require('node:path');
const read=n=>JSON.parse(fs.readFileSync(path.join(__dirname,n),'utf8'));
const base=read('catalogue40.json'),cert=read('four-tail94.json');
assert.equal(cert.rows.length,base.boards.length);let trials=0;const histogram={};
for(let i=0;i<base.boards.length;i++){const w=BigInt(base.boards[i]),r=cert.rows[i];assert.equal(r.length,4);
 for(let missing=0;missing<4;missing++){const code=r[missing],d=Math.floor(code/94),a=code%94;
   assert(Number.isInteger(code)&&d>0&&a>=0&&a+3*d<94&&a+3*d>=90);
   for(let j=0;j<4;j++){const p=a+j*d;assert(p<90?Boolean(w&(1n<<BigInt(p))):p!==90+missing);}
   histogram[d]=(histogram[d]||0)+1;trials++;
 }}
assert.deepEqual(histogram,cert.firstStep);assert.equal(trials,13812);
for(const z of base.visibleExtremizers93){const w=BigInt(z);let blocked=false;
 for(let d=1;3*d<=93;d++)if([1,2,3].every(j=>Boolean(w&(1n<<BigInt(93-j*d))))){blocked=true;break;}
 assert(blocked);
}
console.log(JSON.stringify({baseWords:base.boards.length,trials,firstStep:histogram}));
