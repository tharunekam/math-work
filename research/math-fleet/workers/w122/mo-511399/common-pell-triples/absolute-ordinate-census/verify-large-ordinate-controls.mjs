import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {genericCover} from '../../sadowski-special-fibers/verify_generic_norm_cover.mjs';
const read=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const records=read('./large-ordinate-control-fibers.json');
const old=new Set(read('./three-small-ordinates-fibers.json').map(r=>String(r.abc)));
const charts=new Set(),rows=new Set(),counts={};let classes=0,marks=0;
const gcd=(a,b)=>b?gcd(b,a%b):a,lcm=(a,b)=>a/gcd(a,b)*b;
for(const {row,marked,certificate} of records){
 const [k,l,n,w,D]=[row.k,row.l,row.n,row.w,row.D].map(BigInt),s=l-n;
 assert(k*l<=10000000000n && D===k-n && D>3000000n && k*w*s===n*l*(k+w));
 const A=l*(k+w),B=l*w,C=w*s,S=lcm(lcm(A,B),C),abc=[S/A,S/B,S/C].map(Number);
 assert.deepEqual(abc,certificate.abc);assert(!old.has(String(abc)));charts.add(String(abc));
 rows.add([k,l,n,w].map(String).join(','));
 assert.equal(marked.length,1);
 const [x,y]=marked[0].map(BigInt);assert(y>1000000n&&D%y===0n);
 assert.equal(abc.reduce((s,a)=>s*(1n+x*BigInt(a)),1n),y*y);
 assert(certificate.marks.some(([u,v])=>u===String(x)&&v===String(y)));
 assert.deepEqual(genericCover(abc),certificate);
 for(const [u,v] of certificate.marks)assert.equal(abc.reduce((p,a)=>p*(1n+BigInt(u)*BigInt(a)),1n),BigInt(v)**2n);
 counts[certificate.marks.length]=(counts[certificate.marks.length]||0)+1;
 classes+=certificate.classes.length;marks+=certificate.marks.length;
}
assert.deepEqual([charts.size,rows.size,records.length,classes,marks],[421,421,421,1278,471]);
assert.deepEqual(counts,{1:376,2:40,3:5});
console.log(JSON.stringify({curves:charts.size,classes,marks,counts}));
