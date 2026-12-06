import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const packet=JSON.parse(readFileSync(new URL('./skew-39.json',import.meta.url),'utf8'));
function reflectedSearch(n,doubles,maxHoles,prefix=[],stopAtOne=true,useReflection=true){
 const rows=[],seen=new Set(),D=new Set(doubles),inc=Array.from({length:n+1},()=>[]);
 if(D.size!==doubles.length||[...D].some(x=>x<1||x>n))throw Error("Double selection");
 for(let d=1;3*d<2*n;d++)for(let a=1;a+3*d<=2*n;a++){
   const signed=[a,a+d,a+2*d,a+3*d].map(x=>x<=n?x:x-2*n-1).filter(x=>!D.has(Math.abs(x)));
   if(signed.some(s=>signed.includes(-s)))continue;
   signed.sort((a,b)=>Math.abs(a)-Math.abs(b));const key=signed.join(',');
   if(seen.has(key))continue;seen.add(key);
   const id=rows.length;rows.push(signed);for(const s of signed)inc[Math.abs(s)].push(s>0?id+1:-id-1);
 }
 const val=new Int8Array(n+1),blocked=new Uint8Array(rows.length),left=Uint8Array.from(rows,r=>r.length);
 const pos=new Int16Array(n+1),neg=new Int16Array(n+1),score=new Int32Array(n+1);
 let contradictions=0,nodes=0,forced=0;const counts=Array(maxHoles+1).fill(0),found=[];
 function change(id,dir){
   if(blocked[id])return;const rem=left[id],row=rows[id];
   if(!rem){contradictions+=dir;return;}
   if(rem===1){for(let j=0;j<row.length;j++){const s=row[j],i=Math.abs(s);if(!val[i]){(s>0?pos:neg)[i]+=dir;return;}}throw Error("Missing literal");}
   const w=(rem===2?32:rem===3?4:1)*dir;
   for(let j=0;j<row.length;j++){const i=Math.abs(row[j]);if(!val[i])score[i]+=w;}
 }
 for(const p of D)val[p]=3;
 for(let id=0;id<rows.length;id++)change(id,1);
 function flip(i,v,dir){
   const ar=inc[i];for(let j=0;j<ar.length;j++){const s=ar[j],id=Math.abs(s)-1;change(id,-1);left[id]-=dir;if((s>0?1:-1)!==v)blocked[id]+=dir;}
   val[i]=dir>0?v:0;
   for(let j=0;j<ar.length;j++)change(Math.abs(ar[j])-1,1);
 }
 function go(holes,free,oriented){
   nodes++;if(contradictions)return false;
   if(!free){counts[holes]++;if(found.length<6){const s=[];for(let i=1;i<=n;i++){if(val[i]===3||val[i]===1)s.push(i);if(val[i]===3||val[i]===-1)s.push(2*n+1-i);}found.push(s.sort((a,b)=>a-b));}return true;}
   let must=0,required=0,best=0,bscore=-1;
   for(let i=1;i<=n;i++)if(!val[i]){if(pos[i]&&neg[i]){must=i;if(++required>maxHoles-holes)return false;}
     else{const sc=(pos[i]+neg[i])*10000+score[i];if(sc>bscore){bscore=sc;best=i;}}}
   if(must){forced++;flip(must,2,1);const yes=go(holes+1,free-1,oriented);flip(must,2,-1);return yes;}
   let yes=false;
   if(!pos[best]){flip(best,1,1);yes=go(holes,free-1,oriented+1);flip(best,1,-1);if(yes&&stopAtOne)return true;}
   if(!neg[best]&&(!useReflection||oriented)){flip(best,-1,1);yes=go(holes,free-1,oriented+1)||yes;flip(best,-1,-1);if(yes&&stopAtOne)return true;}
   if(holes<maxHoles){flip(best,2,1);yes=go(holes+1,free-1,oriented)||yes;flip(best,2,-1);}
   return yes;
 }
 let holes=0,oriented=0;for(const [i,v]of prefix){if(i<1||i>n||val[i]||![-1,1,2].includes(v))throw Error("Invalid prefix");flip(i,v,1);if(v===2)holes++;else oriented++;}
 if(holes<=maxHoles)go(holes,n-D.size-prefix.length,oriented);
 return {n,doubles,maxHoles,prefix,useReflection,clauses:rows.length,nodes,forced,counts,found};
}
const W=packet.witness;assert.equal(new Set(W).size,37);assert(W.every(x=>x>=1&&x<=90&&!W.includes(91-x)));
for(let a=1;a<=90;a++)for(let d=1;a+3*d<=90;d++)assert(![a,a+d,a+2*d,a+3*d].every(x=>W.includes(x)));
assert.deepEqual(packet.records.map(x=>x.prefix),[[[23,1]],[[23,2]]]);
for(const r of packet.records){const v=reflectedSearch(45,[],6,r.prefix,false,true);assert.deepEqual(v.counts,r.counts);assert.equal(v.nodes,r.nodes);assert.equal(v.forced,r.forced);assert(v.counts.every(c=>c===0));console.log(v.prefix,v.nodes);}
