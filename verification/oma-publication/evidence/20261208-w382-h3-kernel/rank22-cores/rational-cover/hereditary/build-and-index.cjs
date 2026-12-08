"use strict";
function prepareHereditary(word,tree,caps) {
  const left=Array.from({length:45},(_,i)=>i).filter(i=>Math.floor(word/2**i)%2);
  const leftBits=left.map(i=>1n<<BigInt(i));
  const all=Array.from({length:45},()=>[]);
  for(let a=0;a<90;a++)for(let d=1;a+3*d<90;d++){
    const row=[a,a+d,a+2*d,a+3*d];
    for(const p of row)if(p>=45)all[p-45].push(row.filter(x=>x!==p));
  }
  const leaves=[];
  function flatten(t,yes,no){
    if(t[0]===1){let p=45+t[1];no.add(p);flatten(t[2],yes,no);no.delete(p);yes.add(p);flatten(t[3],yes,no);yes.delete(p);return;}
    if(t[0]!==0)throw Error("unsupported conflict row");
    const sums=new Int32Array(90);let payable=0;
    for(const r of t[2]){
      const unit=r[0]===0,a=unit?45+r[1]:r[1],d=unit?1:r[2],n=unit?1:r[3],w=r.at(-1);
      for(let j=0;j<n;j++)sums[a+j*d]+=w;payable+=w*caps[n];
    }
    for(const p of yes)payable-=sums[p];
    const lower=[];const original=new Set([...left,...yes]);
    for(let p=45;p<90;p++){
      if(yes.has(p)||no.has(p)||sums[p]>=1000)continue;
      const clauses=all[p-45].filter(ap=>ap.every(x=>original.has(x)))
        .map(ap=>ap.filter(x=>x<45).reduce((m,x)=>m|(1n<<BigInt(x)),0n));
      if(!clauses.length)throw Error("original word has a non-covered right position");
      if(clauses.some(m=>m===0n))continue;
      lower.push([...new Set(clauses)]);
    }
    leaves.push({payable,fixedRight:yes.size,costs:left.map(p=>sums[p]),lower});
  }
  flatten(tree,new Set(),new Set());
  function works(kept,target){
    for(const leaf of leaves){
      let cost=leaf.payable;
      for(let j=0;j<left.length;j++)if(kept&leftBits[j])cost-=leaf.costs[j];
      if(cost>=1000*(target+1-leaf.fixedRight))return false;
      for(const alternatives of leaf.lower)if(!alternatives.some(mask=>(kept&mask)===mask))return false;
    }
    return true;
  }
  const initial=BigInt(word);
  if(!works(initial,17))throw Error("original H3 constraint failed");
  const load=new Map(left.map((site,j)=>[site,leaves.reduce((s,l)=>s+l.costs[j],0)]));
  const order=left.slice().sort((a,b)=>load.get(a)-load.get(b)||a-b);
  const orders=[order,order.slice().reverse(),left,left.slice().reverse()];
  function findCores(target){
    const result=new Set();
    for(const ord of orders){let kept=initial;
      for(const site of ord){const next=kept&~(1n<<BigInt(site));if(works(next,target))kept=next;}
      result.add(Number(kept));
    }
    return [...result].sort((a,b)=>a-b);
  }
  return {works,findCores,left};
}

function makeCoreSearch(entries){
 const block=2**15,mask=block-1;
 const parts=n=>[n%block,Math.floor(n/block)%block,Math.floor(n/(block*block))];
 const population=n=>{let t=0;while(n){n&=n-1;t++;}return t;};
 let base=new Map();
 const used=new Set(),raw=entries.filter(([c])=>{if(used.has(c))return false;used.add(c);return true;})
   .map(row=>{const v=parts(row[0]);return {row,a:v[0],b:v[1],c:v[2],rank:v.reduce((s,p)=>s+population(p),0)};})
   .sort((x,y)=>x.rank-y.rank||x.row[0]-y.row[0]);
 function dominates(a,b,c){
  let part=a;
  while(true){
   const candidates=base.get(part);
   if(candidates)for(const q of candidates)if((b&q.b)===q.b&&(c&q.c)===q.c)return true;
   if(!part)return false;part=(part-1)&a;
  }
 }
 const minimal=[];
 for(const row of raw){if(dominates(row.a,row.b,row.c))continue;minimal.push(row.row);
  let group=base.get(row.a);if(!group)base.set(row.a,group=[]);group.push(row);}
 const table=Array.from({length:block},()=>null);
 function find(word){
   const [a,b,c]=parts(word);
   let arr=table[a];
   if(!arr){const eligible=[];let p=a;
    while(true){const q=base.get(p);if(q)for(const row of q)eligible.push(row.b,row.c);
     if(!p)break;p=(p-1)&a;}
    arr=Uint16Array.from(eligible);table[a]=arr;
   }
   for(let i=0;i<arr.length;i+=2)if((b&arr[i])===arr[i]&&(c&arr[i+1])===arr[i+1])return true;
   return false;
 }
 return {minimal,find};
}
module.exports={prepareHereditary,makeCoreSearch};
