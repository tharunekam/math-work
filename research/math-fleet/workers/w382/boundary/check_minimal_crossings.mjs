/** Check an irredundant family of physical crossing progressions. Omitting
 * any retained progression leaves an explicit feasible pair for the rest. */
import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';

function restrictedFamily(words, long, tiny){
  const n=words.length, span=Math.ceil(n/32),columns=Array.from({length:45},()=>new Uint32Array(span));
  for(let i=0;i<n;i++){const a=words[i];for(let j=0;j<45;j++)if(Math.floor(a/2**j)%2)columns[j][i>>>5]|=1<<(i%32);}
  const packed=columns.map(c=>BigInt('0x'+Array.from(c,v=>v.toString(16).padStart(8,'0')).reverse().join('')));
  const all=(1n<<BigInt(n))-1n,rows=[],inside=Array.from({length:45},()=>[]);
  for(let d=1;3*d<90;d++)for(let a=0;a<45&&a+3*d<90;a++){
    const pts=[a,a+d,a+2*d,a+3*d];if(pts[3]<45){const other=2**pts[2]+2**pts[3];inside[pts[1]].push([other|0,Math.floor(other/2**32),2**a]);continue;}
    let bad=all,left=0;for(const p of pts){if(p<45)left+=2**p;else bad&=packed[p-45];}
    if(bad)rows.push({a,d,left,lo:left|0,hi:Math.floor(left/2**32),bad});
  }
  const irredundant=rows.map((r,i)=>i).filter(i=>!rows.some((q,j)=>{
    if(i===j)return false;const r=rows[i];if((r.lo&q.lo)!==q.lo||(r.hi&q.hi)!==q.hi||(r.bad&q.bad)!==r.bad)return false;
    return q.left!==r.left||q.bad!==r.bad||j<i;
  }));
  const mask=[];for(let i=0;i<46;i++)mask[i]=(1n<<BigInt(i))-1n;
  function search(selected,threshold=20,first=true){
    const at=Array.from({length:45},()=>[]);for(const i of selected)at[rows[i].a].push(rows[i]);
    let nodes=0,checks=0,skip=0,win;
    function visit(n,w,banned,need,cs){
      if(first&&win)return;nodes++;if(cs===0n)return;
      if(!need){win={left:w,right:words[(cs&-cs).toString(2).length-1]};return;}
      const available=Number(mask[n]&~banned);const cap=available<1048576?tiny[available]:long.get(available);
      if(cap===undefined)throw Error('missing physical mask '+available);
      if(cap<need)return;
      const j=n-1;
      visit(j,w,banned,need,cs);
      const bit=1n<<BigInt(j);
      if(banned&bit || first&&win)return;
      const wl=w+2**j,l=wl|0,h=Math.floor(wl/2**32);let active=cs,b=banned;
      for(const r of at[j]){if((l&r.lo)===r.lo&&(h&r.hi)===r.hi){checks++;active&=~r.bad;if(!active)break;}}
      if(active)for(const [x,y,z] of inside[j])if((l&x)===x&&(h&y)===y)b|=BigInt(z);
      visit(j,wl,b,need-1,active);
    }
    visit(45,0,0n,threshold,all);
    return {nodes,checks,win};
  }
  function hits(pair,selected){
    const w=BigInt(pair.left),v=BigInt(pair.right)<<45n,bits=w|v;
    return selected.filter(i=>{const {a,d}=rows[i];for(let k=0;k<4;k++)if(!((bits>>BigInt(a+k*d))&1n))return false;return true;});
  }
  return {rows,irredundant,search,hits};
}
function tinyCapacity(){
 const A=new Uint8Array(1048576);
 for(let w=1;w<A.length;w++){let valid=true;for(let d=1;3*d<20;d++){if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d))){valid=false;break;}}if(valid)A[w]=A[w>>>1]+(w&1);}
 for(let b=1;b<A.length;b*=2)for(let p=0;p<A.length;p+=2*b)for(let j=p+b;j<p+2*b;j++)if(A[j-b]>A[j])A[j]=A[j-b];
 return A;
}

const read=f=>readFileSync(new URL(f,import.meta.url),'utf8');
const record=JSON.parse(read('matrix/minimal-class1461.json'));
const words=JSON.parse(read('matrix/rank20-class1461.json')).words;
const long=new Map(read('matrix/long-capacities.tsv').trim().split('\n').map(l=>l.split('\t').map(Number)));
const tiny=tinyCapacity();
assert.equal(createHash('sha256').update(tiny).digest('hex'),'e7d07c87809a9c40c6c9d5042ffb881e4ec54879a2295368f279e5d93c02c1e5');
const solver=restrictedFamily(words,long,tiny);
const keep=record.necessary_witnesses.map(x=>{
  const index=solver.rows.findIndex(r=>r.a===x.a && r.d===x.d);
  assert(index>=0);
  return index;
});
assert.equal(new Set(keep).size,103);
const report=solver.search(keep);
assert(!report.win);
assert.equal(report.nodes,record.final_nodes);
for(let i=0;i<keep.length;i++){
  const w=record.necessary_witnesses[i],left=BigInt(w.left);
  assert(words.includes(w.right));
  assert.equal(left.toString(2).replaceAll('0','').length,20);
  for(let d=1n;3n*d<45n;d++)assert.equal(left&(left>>d)&(left>>(2n*d))&(left>>(3n*d)),0n);
  assert.deepEqual(solver.hits(w,keep),[keep[i]]);
}
console.log(JSON.stringify({irredundant:keep.length,nodes:report.nodes,words:words.length}));
