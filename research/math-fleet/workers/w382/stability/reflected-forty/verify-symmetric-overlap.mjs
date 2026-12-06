import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';

function complement(W,target) {
  const T=new Set(W), X=Array.from({length:90},(_,i)=>i+1).filter(x=>!T.has(x));
  const ix=new Map(X.map((x,i)=>[x,i])), bit=X.map((_,i)=>1n<<BigInt(i));
  const pos=new Map(bit.map((b,i)=>[b,i])), edges=[];
  for(let l=0;l<X.length;l++)for(let r=l+1;r<X.length;r++){
    const h=X[r]-X[l];if(h%3)continue;
    const b=ix.get(X[l]+h/3),c=ix.get(X[r]-h/3);
    if(b!==undefined&&c!==undefined)edges.push(bit[l]|bit[b]|bit[c]|bit[r]);
  }
  let nodes=0;
  function possible(rows,budget) {
    nodes++;
    if(!rows.length)return true;
    if(budget<=0||rows.includes(0n))return false;
    const degree=new Uint16Array(X.length);
    let used=0n,disjoint=0;
    for(const e of rows){
      if(!(e&used)){used|=e;if(++disjoint>budget)return false;}
      for(let m=e;m;m&=m-1n)degree[pos.get(m&-m)]++;
    }
    let p=0;for(let i=1;i<X.length;i++)if(degree[i]>degree[p])p=i;
    const b=bit[p];
    return possible(rows.filter(e=>!(e&b)),budget-1)||possible(rows.map(e=>e&~b),budget);
  }
  const yes=possible(edges,X.length-target);
  return {target,yes,nodes,edges:edges.length};
}

function overlap(W,depth,firstRange) {
  const Wset=new Set(W),outside=Array.from({length:90},(_,i)=>i+1).filter(x=>!Wset.has(x));
  const insideIndex=new Int16Array(91),outsideIndex=new Int16Array(91);
  W.forEach((p,i)=>insideIndex[p]=i);outside.forEach((p,i)=>outsideIndex[p]=i);
  const owner=[],incident=W.map(()=>[]),checks=outside.map(()=>[]);
  for(let h=1;3*h<=89;h++)for(let a=1;a+3*h<=90;a++){
    const row=[a,a+h,a+2*h,a+3*h],outs=row.filter(x=>!Wset.has(x));
    if(outs.length===0)throw Error('Invalid reference set');
    if(outs.length===1){
      const id=owner.length;owner.push(outsideIndex[outs[0]]);
      for(const p of row)if(Wset.has(p))incident[insideIndex[p]].push(id);
    }else for(const p of outs)checks[outsideIndex[p]].push(...row.filter(x=>x!==p));
  }
  const degree=new Uint8Array(50),cover=new Uint8Array(owner.length),present=new Uint8Array(91);
  for(const i of owner)degree[i]++;
  for(const p of W)present[p]=1;
  const low=new Int32Array(50),high=new Int32Array(50);
  for(let i=0;i<50;i++)if(i<32)low[i]=1<<i;else high[i]=1<<(i-32);
  if(degree.some(v=>v===0))throw Error('Expected a maximal starting set');
  let enabled=0,mask0=0,mask1=0;
  const visited=new Array(depth+1).fill(0),qualified=visited.slice(),nodes=visited.slice(),hits=[];
  function remove(i){
    present[W[i]]=0;const list=incident[i];
    for(let j=0;j<list.length;j++){
      const id=list[j];if(cover[id]++!==0)continue;
      const p=owner[id];if(--degree[p]===0){enabled++;mask0|=low[p];mask1|=high[p];}
    }
  }
  function restore(i){
    present[W[i]]=1;const list=incident[i];
    for(let j=0;j<list.length;j++){
      const id=list[j];if(--cover[id]!==0)continue;
      const p=owner[id];if(degree[p]++===0){enabled--;mask0^=low[p];mask1^=high[p];}
    }
  }
  function addOutside(d,need,options,start){
    nodes[d]++;
    if(need===0){hits.push(Array.from({length:90},(_,j)=>j+1).filter(x=>present[x]));return;}
    for(let j=start;j<=options.length-need;j++){
      const p=options[j],rows=checks[p];let safe=true;
      for(let k=0;k<rows.length;k+=3)if(present[rows[k]]&&present[rows[k+1]]&&present[rows[k+2]]){safe=false;break;}
      if(safe){present[outside[p]]=1;addOutside(d,need-1,options,j+1);present[outside[p]]=0;}
    }
  }
  function visit(d,start){
    visited[d]++;
    if(enabled>=d+1){
      qualified[d]++;const options=[];
      for(let v=mask0;v;v&=v-1)options.push(31-Math.clz32(v&-v));
      for(let v=mask1;v;v&=v-1)options.push(63-Math.clz32(v&-v));
      addOutside(d,d+1,options,0);
    }
    if(d===depth)return;
    for(let i=start;i<W.length;i++){remove(i);visit(d+1,i+1);restore(i);}
  }
  if(firstRange[0]===0)visited[0]=1;
  for(let i=firstRange[0];i<firstRange[1];i++){remove(i);visit(1,i+1);restore(i);}
  if(cover.some(x=>x)||enabled||mask0||mask1)throw Error('Rollback mismatch');
  return {visited,qualified,nodes,hits};
}

const receipt=JSON.parse(readFileSync(new URL('./symmetric-overlap.json',import.meta.url),'utf8'));
const {witness:W,largestComplement:U}=receipt;
function verifyFree(points){
  const T=new Set(points);assert.equal(T.size,points.length);
  assert(points.every(x=>Number.isInteger(x)&&x>=1&&x<=90));
  let tested=0;
  for(let d=1;3*d<90;d++)for(let a=1;a+3*d<=90;a++){
    tested++;assert(![0,1,2,3].every(j=>T.has(a+j*d)));
  }
  assert.equal(tested,1305);
}
verifyFree(W);verifyFree(U);
assert.equal(W.length,40);assert.equal(U.length,33);
assert(W.every(x=>W.includes(91-x)));assert(U.every(x=>!W.includes(x)));
assert.deepEqual(complement(W,34),receipt.upper);
assert.deepEqual(overlap(W,8,[0,40]),receipt.aboveOverlap);
console.log('The complement has capacity 33; any 41-point free set intersects the symmetric witness in 8 through 31 points.');
