import fs from 'node:fs';
import assert from 'node:assert/strict';

function deletingLineThreshold(rows,cutoff,target=10){
 const lines=rows.map(r=>r.reduce((m,x)=>m|1<<x,0)), all=(1<<26)-1;
 const wt=new Uint8Array(8192);for(let i=1;i<8192;i++)wt[i]=wt[i>>>1]+(i&1);
 const boundary=new Int32Array(8192),seeds=[];
 for(let m=0;m<8192;m++){let b=0;for(let j=0;j<26;j++)if(wt[m&lines[j]]===2)b|=1<<j;boundary[m]=b;if(wt[m]===3&&!lines.includes(m))seeds.push(m);}
 const bindex=x=>31-Math.clz32(x);const seen=new Set(),hist=new Array(cutoff+1).fill(0);let exhibit=null;
 function witness(del){for(let base of seeds){let m=base,list=0;while(wt[m]<target){let b=boundary[m]&~del;if(!b)break;let k=b&-b;list|=k;m|=lines[bindex(k)];}if(wt[m]>=target)return list;}return 0;}
 function rec(del,n){if(seen.has(del))return false;seen.add(del);hist[n]++;let w=witness(del);if(!w){exhibit=lines.flatMap((r,i)=>(del>>i)&1?[i]:[]);return true;}if(n===cutoff)return false;while(w){let b=w&-w;if(rec(del|b,n+1))return true;w^=b;}return false;}
 const ok=rec(0,0);return {cutoff,ok,exhibit,hist,states:seen.size};
}

function closedSubsetThreshold(rows,k,limit=500000){
 const lines=rows.map(r=>r.reduce((m,x)=>m|(1<<x),0)),wt32=x=>{x=x-((x>>>1)&0x55555555);x=(x&0x33333333)+((x>>>2)&0x33333333);return (((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24);};
 const seeds=[];for(let m=0;m<8192;m++)if(wt32(m)===3&&!lines.includes(m))seeds.push(m);
 const by=seeds.map(()=>[]);for(let s=0;s<8192;s++){let n=wt32(s);if(n<3||n>9)continue;let b=0;for(let i=0;i<26;i++)if(wt32(s&lines[i])===2)b|=1<<i;if(wt32(b)>k)continue;
  for(let j=0;j<seeds.length;j++)if((seeds[j]&s)===seeds[j])by[j].push(b);
 }
 const minimal=list=>{const keep=[];for(let x of [...new Set(list)].sort((a,b)=>wt32(a)-wt32(b)))if(!keep.some(y=>(x&y)===y))keep.push(x);return keep;};
 for(let i=0;i<by.length;i++)by[i]=minimal(by[i]);
 const seen=new Set();let answer=null,cut=false;
 function explore(d){
  if(seen.has(d))return false;seen.add(d);if(seen.size>=limit){cut=true;return false;}
  let best=null;
  for(const list of by){
   if(list.some(b=>(b&d)===b))continue;
   const opts=[];for(let b of list){let e=d|b;if(wt32(e)<=k)opts.push(e);}if(!opts.length)return false;
   if(!best||opts.length<best.length)best=opts;
  }
  if(best===null){answer=d;return true;}
  for(let e of minimal(best))if(explore(e)||cut)return answer!==null;
  return false;
 }
 const ok=explore(0);return {ok,cut,states:seen.size,answer,lists:by.map(a=>a.length)};
}

const systems=JSON.parse(fs.readFileSync(new URL('systems.json',import.meta.url),'utf8'));
for(const [pasches,model] of Object.entries(systems)){
  const rows=model.lines, pairs=new Set();
  assert.equal(rows.length,26);
  for(const r of rows){assert.equal(new Set(r).size,3);assert(r.every(x=>Number.isInteger(x)&&x>=0&&x<=12));for(let j=0;j<3;j++)for(let i=0;i<j;i++){const key=[r[i],r[j]].sort((a,b)=>a-b).join(',');assert(!pairs.has(key));pairs.add(key);}}
  assert.equal(pairs.size,78);
  let pasch=0;for(let a=0;a<26;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++)for(let d=0;d<c;d++)if(new Set([...rows[a],...rows[b],...rows[c],...rows[d]]).size===6)pasch++;
  assert.equal(pasch,Number(pasches));
  const generated=deletingLineThreshold(rows,11);
  assert.equal(generated.ok,false);
  const closed=closedSubsetThreshold(rows,11);
  assert.equal(closed.cut,false);assert.equal(closed.ok,false);
  const keep=rows.filter((_,i)=>!model.avoiding14.includes(i));assert.equal(keep.length,14);
  let maximum=0;
  for(let a=0;a<13;a++)for(let b=0;b<a;b++)for(let c=0;c<b;c++){
    const S=new Set([a,b,c]);let old=-1;
    while(old!==S.size){old=S.size;for(let r of keep)if(r.filter(x=>S.has(x)).length>=2)for(let x of r)S.add(x);}
    maximum=Math.max(maximum,S.size);
  }
  assert(maximum<=9);
  console.log('Pasch count',pasch,'witness recursion',generated.states,'closed-subset recursion',closed.states,'14-line counterexample maximum hull',maximum);
}
