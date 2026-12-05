'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');

function verifyBinary(db,guard,words,partial){const clauses=db.map(c=>c.slice()),N=278,watch=Array.from({length:2*(N+1)+2},()=>[]),v=new Int8Array(N+1),trail=[],at=x=>2*Math.abs(x)+(x<0?1:0),val=x=>Math.sign(x)*v[Math.abs(x)],units=[];let head=0;
function assign(x){const y=val(x);if(y)return y>0;v[Math.abs(x)]=Math.sign(x);trail.push(x);return true}for(let i=0;i<clauses.length;i++){const c=clauses[i];if(!c.length)throw Error('empty input row');if(c.length===1){units.push(c[0]);continue}watch[at(c[0])].push(i);watch[at(c[1])].push(i)}
function prop(){while(head<trail.length){const f=-trail[head++],ls=watch[at(f)];
for(let i=0;i<ls.length;){const no=ls[i],c=clauses[no];if(c[0]!==f){if(c[1]!==f)throw Error('watch index');[c[0],c[1]]=[c[1],c[0]]}if(val(c[1])>0){i++;continue}
let j=2;while(j<c.length&&val(c[j])<0)j++;if(j<c.length){const replacement=c[j];c[j]=c[0];c[0]=replacement;ls[i]=ls[ls.length-1];ls.pop();watch[at(replacement)].push(no);continue}if(!assign(c[1]))return false;i++}}return true}
function undo(m){while(trail.length>m)v[Math.abs(trail.pop())]=0;head=Math.min(head,m)}
let seed=true;
for(const l of units.concat(guard)){if(!Number.isInteger(l)||!l||Math.abs(l)>N)throw Error('range');if(!assign(l))seed=false}
let cursor=0,leaves=0,decisions=0,path=[],fragments=[];
function visit(){if(cursor===words.length)return false;const p=words[cursor++],ok=seed&&prop();if(!p){if(ok)throw Error('terminal lacks original contradiction at '+(cursor-1));leaves++;return true}if(!ok||Math.abs(p)>N||val(p))throw Error('invalid binary decision '+p+' at '+(cursor-1));decisions++;const m=trail.length,left=cursor;assign(p);path.push(p);const l=visit();path.pop();undo(m);if(!l)return false;const right=cursor;assign(-p);path.push(-p);const r=visit();path.pop();undo(m);if(!r){fragments.push({begin:left,end:right,guard:guard.concat(path,p)});return false}return true}const complete=visit();if(cursor!==words.length||(!partial&&!complete))throw Error('unconsumed or truncated binary proof');if(complete)fragments=[{begin:0,end:words.length,guard:guard.slice()}];return {complete,words:cursor,leaves,decisions,fragments}}

const [formula, fixture, input, raw, output, mode] = process.argv.slice(2);
const source = fs.readFileSync(formula);
const hash = crypto.createHash('sha256').update(source).digest('hex');
if (hash !== '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729') throw Error('Unexpected original formula');
const db = source.toString().trimEnd().split('\n').slice(1).map(r=>r.trim().split(/\s+/).map(Number).slice(0,-1));
const control = JSON.parse(fs.readFileSync(fixture));
const good = verifyBinary(db,control.cube,control.preorder,false);
if (!good.complete || good.decisions !== 44 || good.leaves !== 45) throw Error('Known W02 control');
let rejected=false;
try {verifyBinary(db,control.cube,[0],false)} catch {rejected=true}
if (!rejected) throw Error('False terminal was accepted');
const knownSuffix=verifyBinary(db,control.cube,control.preorder.slice(0,-4),true);
for (const q of knownSuffix.fragments) {
  if (!verifyBinary(db,q.guard,control.preorder.slice(q.begin,q.end),false).complete) throw Error('Invalid independently recovered control fragment');
}
const g = JSON.parse(fs.readFileSync(input));
const b = fs.readFileSync(raw);
if (b.length % 2) throw Error('Odd source-tape length');
const words = new Int16Array(b.length/2);
for(let i=0; i<words.length; i++) words[i]=b.readInt16LE(i*2);
const q=verifyBinary(db,g,words,mode==='partial');
for (const frag of q.fragments) {
  const f=verifyBinary(db,frag.guard,words.subarray(frag.begin,frag.end),false);
  frag.original_leaves=f.leaves;frag.original_decisions=f.decisions;
  if (f.leaves!==f.decisions+1 || !f.complete) throw Error('Invalid recovered source fragment');
}
fs.writeFileSync(output,JSON.stringify(q,null,2)+'\n');
console.log('Original-source binary replay',q.complete,q.decisions,q.leaves,q.fragments.length);
