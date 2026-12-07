// node replay-projected-412.mjs rows.bin clauses-206.json membership-206-canonical-cells.json native-412.json
import {readFileSync} from "node:fs";
import {inflateSync} from "node:zlib";
import {createHash} from "node:crypto";
import assert from "node:assert/strict";
const [rowFile,triFile,planeFile,receiptFile]=process.argv.slice(2);
const raw=readFileSync(rowFile);
const hash=b=>createHash('sha256').update(b).digest('hex');
assert.equal(hash(raw),'1d3051bff86a057d68b3fc561c6115905b9fc2115d6d1ce052eed967df4fa5f5');
const first=JSON.parse(readFileSync(triFile)),second=JSON.parse(readFileSync(planeFile));
const receipt=JSON.parse(readFileSync(receiptFile));
const N=2187, neg=new Uint16Array(N);
for(let k=1;k<N;++k)neg[k]=((3-k%3)%3)+3*neg[Math.floor(k/3)];
function add(x,y){let a=0;for(let i=1;i<N;i*=3)a+=i*((Math.floor(x/i)%3+Math.floor(y/i)%3)%3);return a;}
function canonical(x,t){return N*Math.min(x,neg[x],add(x,t),neg[add(x,t)],add(x,neg[t]),neg[add(x,neg[t])])+t;}
const base=new Set([N]),marks=[];
const C=first.catalogue;
const vertices=C.rows.map(r=>3*r.reduce((a,b)=>3*a+b,0));
for(const [a,b,c] of C.specification){
  const p=[vertices[a]+C.phases[a],vertices[b]+C.phases[b],vertices[c]+(1+C.phases[c])%3];
  const t=add(add(p[0],p[1]),p[2]);const arms=p.map((x,i)=>{const d=add(x,neg[p[(i+1)%3]]);return Math.min(d,neg[d]);});
  base.add(canonical(arms[0],t));marks.push(new Set([...arms,Math.min(t,neg[t])]));
}
assert.equal(base.size,37);assert.equal(marks.length,36);
const rows=[],index=new Map(),entails=new Map(),owners=new Map(),counts=new Map(),idsByRoot=new Map();
for(let pos=0;pos<raw.length;pos+=55){
  const s=raw[pos],id=raw.readUInt16LE(pos+1), row={s,id,v:new Set(),axis:new Set(),short:new Set()};
  for(let k=0;k<13;++k){
    const d=raw.readUInt16LE(pos+3+4*k),t=raw.readUInt16LE(pos+5+4*k);
    row.axis.add(d);if(!t)row.short.add(d);
    const key=canonical(d,t);if(!base.has(key))row.v.add(key);
  }
  assert.equal(row.v.size,6);for(const d of marks[s])assert(row.axis.has(d));
  for(const key of row.v)if(key%N){
    let a=entails.get(key);
    if(!a){a=new Set(row.v);entails.set(key,a);owners.set(key,s);}
    else for(const v of a)if(!row.v.has(v))a.delete(v);
    assert.equal(owners.get(key),s);counts.set(key,1+(counts.get(key)||0));
    const d=Math.floor(key/N),t=key%N, D=new Set([d,add(d,t),add(d,neg[t]),t].map(q=>Math.min(q,neg[q])));
    assert.equal(D.size,4);assert.equal([...D].filter(q=>marks[s].has(q)).length,1);
  }
  rows.push(row);index.set(s+','+id,row);
}
assert.equal(rows.length,59984);assert.equal(entails.size,33121);
const memo=new Map;
function consequence(k){
  if(memo.has(k))return memo.get(k);
  const facts=new Set([k]);for(const h of facts)for(const v of entails.get(h)||[])facts.add(v);
  memo.set(k,facts);return facts;
}
const clauses=[...first.records.map(r=>r.cells),...second];assert.equal(clauses.length,412);
const cls=new Map;
for(const c of clauses){if(!cls.has(c[0]))cls.set(c[0],[]);cls.get(c[0]).push(c);}
function clash(set){for(const k of set)for(const c of cls.get(k)||[])if(c.every(x=>set.has(x)))return true;return false;}
for(const row of rows){
  assert(!clash(row.v));
  const c=new Set;for(const k of row.v)for(const v of consequence(k))c.add(v);
  assert(!clash(c));
}
if(!receipt.conditional_binary_consequences){
  const bytes=inflateSync(Buffer.from(receipt.binary_zlib_base64,"base64"));
  assert.equal(hash(bytes),receipt.binary_raw_sha256);
  receipt.conditional_binary_consequences=JSON.parse(bytes);
}
const pairs=new Set;let certificateChecks=0,carriedRoots=0,previouslyCompatible=0;
for(const [a,b,j,x,y] of receipt.conditional_binary_consequences){
  assert(a<b&&Number.isSafeInteger(j)&&j>=0&&j<clauses.length);
  const key=a+','+b;assert(!pairs.has(key));pairs.add(key);
  const A=consequence(a),B=consequence(b);
  for(const c of clauses[j]){assert(A.has(c)||B.has(c));++certificateChecks;}
  for(const [k,u] of [[a,x],[b,y]]){
    if(u===null){assert(!owners.has(k));continue;}
    const row=index.get(u.join(','));assert(row&&row.v.has(k)&&row.s===owners.get(k));++carriedRoots;
  }
  if(x&&y){
    const rx=index.get(x.join(',')),ry=index.get(y.join(','));
    const common=[...rx.axis].filter(d=>ry.axis.has(d));
    if(rx===ry)assert.deepEqual(x,y);
    else{assert.notEqual(rx.s,ry.s);assert(common.length<=1&&common.every(d=>rx.short.has(d)&&ry.short.has(d)));}
    ++previouslyCompatible;
  }
}
assert.equal(pairs.size,28955);
console.log(JSON.stringify({nativeRows:rows.length,nativeCarrierGroups:entails.size,triangleAndMembershipClauses:clauses.length,forbiddenSignedPairs:pairs.size,consequentObstructionLiteralsChecked:certificateChecks,exhibitedCarriedRoots:carriedRoots,compatibleTwoNativeExemplars:previouslyCompatible,unconditionalNativeEliminations:0,exit:0}));
