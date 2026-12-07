import assert from 'node:assert/strict';
import {readFileSync,readdirSync} from 'node:fs';
import {fileURLToPath} from 'node:url';

const read = name => readFileSync(new URL(name,import.meta.url),'utf8');
const rows = [0,26,52].flatMap(i=>JSON.parse(read('../part-'+String(i).padStart(3,'0')+'.json')).rows);
const domain = [...new Set(rows.flatMap(r=>r.left21))].sort((a,b)=>a-b);
const proofs = [];
for(const page of readdirSync(fileURLToPath(new URL('.',import.meta.url))).filter(n=>/^OppositeHalf\d\d\.lean$/.test(n)).sort()){
  for(const match of read(page).matchAll(/^private def tree(\d+) : Cert := (.+)$/gm)){
    proofs.push([Number(match[1]),match[2]]);
  }
}
assert.deepEqual(proofs.map(([w])=>w),domain);

function validateTree(left,term){
 const tokens=term.match(/\.\w+|\d+|[\[\](),]/g);let i=0,nodes=0,groups=0,leaves=0;
 const full=(1n<<90n)-1n,lmask=(1n<<45n)-1n;function check(c,e){if(!c)throw Error(e)}
 function take(v){check(tokens[i++]===v,'bad tree encoding')}
 function progression(s){for(let d=1n;3n*d<90n;d++)if(s&(s>>d)&(s>>(2n*d))&(s>>(3n*d)))return true;return false}
 function count(s){let n=0;for(;s;s&=s-1n)n++;return n}
 function visit(on,off){
   nodes++;take('(');const op=tokens[i++],v=BigInt(tokens[i++]);
   if(op==='.fork'){check(45n<=v&&v<90n,'invalid split');const b=1n<<v;check(!((on|off)&b),'repeated split');visit(on,off|b);visit(on|b,off)}
   else{leaves++;check(op==='.cap'&&v<=full&&(on&v)===on&&!(off&v),'invalid cap');let used=0n,k=0;take('[');
     while(tokens[i]!==']'){take('[');let group=0n;for(;;){const j=BigInt(tokens[i++]);check(j>=45n&&j<90n,'invalid group position');const b=1n<<j;check(!(b&group),'repeated site');group|=b;if(tokens[i]!==',')break;i++}take(']');check(group&&!(used&group)&&(group&v)===group&&progression(on|group),'bad disjoint obstruction');used|=group;groups++;k++;if(tokens[i]===',')i++}
     take(']');check(count(v)-k<41,'inadequate capacity');
     for(let bad=full&~(off|v);bad;bad&=bad-1n)check(progression(on|(bad&-bad)),'unjustified excluded coordinate');
   }take(')')
 }
 check(count(left)===21&&left<=lmask&&!progression(left),'invalid fixed 21-point half');
 visit(left,lmask^left);check(i===tokens.length,'trailing material');return {nodes,leaves,groups}
}
const totals={nodes:0,leaves:0,groups:0};
for(const [w,term] of proofs){
  const stats=validateTree(BigInt(w),term);
  for(const key of Object.keys(totals))totals[key]+=stats[key];
}
assert.deepEqual(totals,{nodes:85942,leaves:43450,groups:276843});
console.log(JSON.stringify({source_catalogues:rows.length,distinct_fixed_halves:domain.length,...totals}));
