import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const record=JSON.parse(readFileSync(new URL('./reflection-pair-lower-bound.json',import.meta.url),'utf8'));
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
function nearSkew(points,budget,prefix=[],stopAtOne=true,doubles=[]){
 const n=points/2, ar=[],seen=new Set(),both=new Set(doubles);
 for(let d=1;3*d<points;d++)for(let a=1;a+3*d<=points;a++){
   const signed=[a,a+d,a+2*d,a+3*d].map(x=>x<=n?x:x-points-1).filter(x=>!both.has(Math.abs(x)));
   if(signed.some(s=>signed.includes(-s)))continue;
   signed.sort((a,b)=>Math.abs(a)-Math.abs(b));
   const k=signed.join(',');if(!seen.has(k)){seen.add(k);ar.push(signed);}
 }
 const val=new Int8Array(n+1),unitPos=new Int16Array(n+1),unitNeg=new Int16Array(n+1),score=new Int32Array(n+1);
 const list=[],countByHole=Array(budget+1).fill(0);let nodes=0,forced=0,dead=0;
 function go(hole,left){
   nodes++;unitPos.fill(0);unitNeg.fill(0);score.fill(0);
   for(const row of ar){
     let present=0,last=0,active=true;
     for(const s of row){let i=Math.abs(s),v=val[i],w=s>0?1:-1;
       if(v===w){present++;continue;}if(v!==0){active=false;break;}last=s;
     }
     if(!active)continue;
     if(present===row.length){dead++;return false;}
     if(present===row.length-1){const i=Math.abs(last);if(last>0)unitPos[i]++;else unitNeg[i]++;}
     else{const left=row.length-present,wt=left===2?32:left===3?4:1;for(const s of row){let i=Math.abs(s);if(!val[i])score[i]+=wt;}}
   }
   if(!left){countByHole[hole]++;if(list.length<8)list.push(Array.from(val).slice(1));return true;}
   let fi=0,nforced=0,bi=0,bs=-1;
   for(let i=1;i<=n;i++)if(!val[i]){
     if(unitPos[i]&&unitNeg[i]){nforced++;fi=i;}
     else{const s=(unitPos[i]+unitNeg[i])*10000+score[i];if(s>bs){bs=s;bi=i;}}
   }
   if(nforced>budget-hole){dead++;return false;}
   if(fi){forced++;val[fi]=2;const t=go(hole+1,left-1);val[fi]=0;return t;}
   const pos=unitPos[bi]===0,neg=unitNeg[bi]===0;let yes=false;
   if(pos){val[bi]=1;yes=go(hole,left-1);val[bi]=0;if(yes&&stopAtOne)return true;}
   if(neg){val[bi]=-1;yes=go(hole,left-1)||yes;val[bi]=0;if(yes&&stopAtOne)return true;}
   if(hole<budget){val[bi]=2;yes=go(hole+1,left-1)||yes;val[bi]=0;}
   return yes;
 }
 for(const p of both)val[p]=3;let initHole=0;for(const [i,v] of prefix){if(val[i]||![-1,1,2].includes(v))throw Error('invalid prefix');val[i]=v;if(v===2)initHole++;}
 if(initHole<=budget)go(initHole,n-prefix.length-both.size);
 return {points,budget,prefix,doubles,clauses:ar.length,nodes,forced,dead,countByHole,list};
}
const physicalSmall=(n,D,b)=>{const picked=new Set(D),ct=Array(b+1).fill(0);for(let t=0;t<3**(n-D.length);t++){let m=t,h=0;const s=new Set;for(let i=1;i<=n;i++){if(picked.has(i)){s.add(i);s.add(2*n+1-i);continue;}const v=m%3;m=Math.floor(m/3);if(v===2)h++;else s.add(v===0?i:2*n+1-i);}if(h>b)continue;let good=true;for(const a of s)for(let d=1;a+3*d<=2*n;d++)if(s.has(a+d)&&s.has(a+2*d)&&s.has(a+3*d))good=false;if(good)ct[h]++;}return ct;};
let checks=0;
for(let n=4;n<=9;n++)for(const D of [[],[1],[3,4]])for(let b=0;b<=3;b++){
 assert.deepEqual(reflectedSearch(n,D,b,[],false,false).counts,physicalSmall(n,D,b));checks++;
}
assert.equal(checks,record.smallPhysicalComparisons);
assert.deepEqual(reflectedSearch(45,[],4),record.primary);
for(const r of record.independent){assert.deepEqual(nearSkew(90,4,r.prefix,true,[]),r);assert.equal(r.list.length,0);}
assert.deepEqual(record.independent.map(r=>r.prefix),[[[23,1]],[[23,2]]]);
assert.equal(record.primary.found.length,0);
assert.deepEqual(reflectedSearch(45,[],5),record.noForty);
assert.equal(record.noForty.found.length,0);
console.log('Verified that every 41-set has at least two full reflection pairs.');
