import fs from "node:fs";
import crypto from "node:crypto";
const pop=new Uint8Array(4096);for(let i=1;i<4096;i++)pop[i]=1+pop[i&(i-1)];
function lex(a,b){for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;}
function unrank(rows,code){
 const left=rows.slice(),order=[];
 while(left.length){const radix=left.length;order.push(left.splice(code%radix,1)[0]);code=Math.floor(code/radix);}
 return order;
}
function reconstruct(order){
 const width=32-Math.clz32(order.reduce((a,b)=>a|b,0)),col=[];
 for(let i=0;i<width;i++){let key=0;for(let j=0;j<order.length;j++)if(order[j]&(1<<i))key|=1<<j;col.push(key);}
 col.sort((a,b)=>a-b);
 return order.map((_,j)=>col.reduce((m,key,i)=>m|(((key>>j)&1)<<i),0));
}
function expand(rows){
 const support=rows.reduce((a,b)=>a|b,0),w=32-Math.clz32(support),min=Math.max(3,...rows.map(m=>pop[m])),loss=rows.reduce((s,m)=>s+pop[m]*(pop[m]-1)/2-1,0),seen=new Set(),sites=[];
 for(let v=0;v<w;v++){let key=0;for(let i=0;i<rows.length;i++)if(rows[i]&(1<<v))key|=1<<i;if(!key||seen.has(key))continue;seen.add(key);sites.push([key,v])}
 const chosen=[[0,0,0]];for(const [key,v]of sites){const length=chosen.length;for(let i=0;i<length;i++){const [type,mask,size]=chosen[i];if(size<5&&!(key&type))chosen.push([type|key,mask|(1<<v),size+1]);}}
 const x=[];for(const [type,mask,old]of chosen)for(let n=Math.max(min,old);n<=5;n++){const fresh=n-old;if(w+fresh<=12&&loss+n*(n-1)/2-1<=23)x.push(mask|(((1<<fresh)-1)<<w))}return x;
}
function regular(rows){const support=rows.reduce((a,b)=>a|b,0);return new Set(rows).size===rows.length&&support<4096&&((support+1)&support)===0}
function completed(large) {
  const rows=large.slice();
  for(let hi=1;hi<13;hi++)for(let lo=0;lo<hi;lo++){
    const pair=(1<<hi)|(1<<lo);
    if(!large.some(m=>(m&pair)===pair))rows.push(pair);
  }
  return rows;
}
function audit(blocks,colors){
  let overlap=0;
  const points=new Uint8Array(169),seen=new Uint16Array(13);
  if(new Set(blocks).size!==blocks.length)throw Error('repeated block');
  for(let i=0;i<blocks.length;i++){
    const m=blocks[i],c=colors[i];
    if(!Number.isInteger(c)||c<0||c>=12)throw Error('not twelve colors');
    for(let j=0;j<i;j++)if(m&blocks[j]){overlap++;if(c===colors[j])throw Error('block collision');}
    for(let hi=0;hi<13;hi++)if(m&(1<<hi)){
      if(seen[hi]&(1<<c))throw Error('per-site conflict');
      seen[hi]|=1<<c;
      for(let lo=0;lo<hi;lo++)if(m&(1<<lo))points[13*hi+lo]++;
    }
  }
  for(let hi=0;hi<13;hi++)for(let lo=0;lo<hi;lo++)if(points[13*hi+lo]!==1)throw Error('point pair multiplicity');
  return overlap;
}
function validate(input,sha){
 let bank=[[]];const ranks=[];
 for(const stage of input.row_orders){
   if(stage.parents!==bank.length||stage.words.length!==bank.length)throw Error('parent order');
   const next=new Map();let count=0;
   for(let i=0;i<bank.length;i++){
     const p=bank[i];if(!regular(p))throw Error('nonregular input');
     let word=BigInt('0x'+stage.words[i]),base=1n<<BigInt(stage.bit_width);
     for(const x of expand(p).sort((a,b)=>a-b)){
       const rows=[x,...p],order=unrank(rows,Number(word%base));word/=base;
       const q=reconstruct(order);if(!regular(q))throw Error('nonregular output');
       next.set(q.join(','),q);count++;
     }
     if(word)throw Error('unused row-order digits');
   }
   bank=[...next.values()].sort(lex);
   const digest=sha(bank.map(row=>row.join(' ')).join('\n')+'\n');
   if(bank.length!==stage.models||digest!==stage.sha256||count!==stage.edges)throw Error('geometric catalogue mismatch');
   ranks.push({rank:stage.rank,models:bank.length,extensions:count,ordered_root:digest});
 }
 const colors=input.colors,ledger=[];let assignments=0,intersections=0,ordinary=0;
 if(colors.length!==Math.ceil(bank.length/16))throw Error('palette length');
 for(let page=0;page<colors.length;page++){
   let word=BigInt('0x'+colors[page]);
   for(const row of bank.slice(16*page,16*page+16)){
     const blocks=completed(row.slice().sort((a,b)=>a-b)),digits=[];
     const ordinaryLength=blocks.length-12;
     for(let k=0;k<ordinaryLength;k++){digits.push(Number(word%16n));word/=16n;}
     for(let c=0;c<12;c++){if(blocks[ordinaryLength+c]!==((1<<12)|(1<<c)))throw Error('spoke');digits.push(c);}
     intersections+=audit(blocks,digits);assignments+=blocks.length;ordinary+=ordinaryLength;
     ledger.push(digits.slice().reverse().map(c=>c.toString(16)).join(''));
   }
   if(word)throw Error('unused ordinary color digits');
 }
 if(bank.length!==4823||assignments!==285357||intersections!==2721128||ordinary!==227481)throw Error('physical totals');
 return {ranks,models:bank.length,assignments,intersections,underlying_point_pairs:78*bank.length,ordinary,ledger_sha256:sha(ledger.join('\n')+'\n')};
}
const [input,output]=process.argv.slice(2);
const receipt=validate(JSON.parse(fs.readFileSync(input,"utf8")),value=>crypto.createHash("sha256").update(value).digest("hex"));
fs.writeFileSync(output,JSON.stringify(receipt,null,2)+"\n");
console.log(JSON.stringify(receipt));
