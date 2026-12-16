import fs from 'node:fs';
import crypto from 'node:crypto';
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
const neighborDigit=[0,1,4,5,6,7,8,9,10,11,2,3],baseDigit=[0,3,4,5,6,7,8,9,10,11,1,2];
function profile(old,values){values.sort((a,b)=>a-b);let key=baseDigit[old];for(const v of values)key=key*16+neighborDigit[v]+1;return key*(16**(12-values.length))}
function numericGroups(rows,passes){const w=32-Math.clz32(rows.reduce((a,b)=>a|b,0));const inc=Array.from({length:w},(_,v)=>rows.flatMap((m,i)=>m&(1<<v)?[i]:[])),pts=rows.map(m=>Array.from({length:w},(_,i)=>i).filter(v=>m&(1<<v)));const ranks=xs=>{const a=[...new Set(xs)].sort((a,b)=>a-b);return xs.map(v=>a.indexOf(v))};let rc=rows.map(()=>0),sc=inc.map(()=>0);for(let i=0;i<passes;i++){rc=ranks(pts.map((vs,j)=>profile(rc[j],vs.map(v=>sc[v]))));if(i+1<passes)sc=ranks(inc.map((is,j)=>profile(sc[j],is.map(k=>rc[k]))));}return [...new Set(rc)].sort((a,b)=>a-b).map(c=>rows.filter((_,j)=>rc[j]===c));}
const factorial=[1,1,2,6,24,120,720,5040,40320,362880];
function replay(stages,sha,stageCallback=()=>{},allSizes=false){
 let bank=[[]];const receipt=[];
 for(const stage of stages){let next=new Map(),count=0;
  if(stage.words.length!==bank.length)throw Error('layer length');
  for(let i=0;i<bank.length;i++){
   const p=bank[i];if(!regular(p))throw Error('nonregular prior');
   let tape=BigInt('0x'+stage.words[i]);
   for(const x of expand(p).filter(x=>allSizes||pop[x]===3).sort((a,b)=>a-b)){
    const rows=[x,...p],classes=numericGroups(rows,3),order=[];
    for(const cl of classes){const base=BigInt(factorial[cl.length]);order.push(...unrank(cl,Number(tape%base)));tape/=base;}
    const model=reconstruct(order);
    if(!regular(model))throw Error('not regular');next.set(model.join(','),model);count++;
   }
   if(tape)throw Error('unused parent digits');
  }
  bank=[...next.values()].sort(lex);
  const root=sha(bank.map(r=>r.join(' ')).join('\n')+'\n');
  if(root!==stage.root||bank.length!==stage.models||count!==stage.edges)throw Error('wrong layer '+stage.rank);
  const record={rank:stage.rank,parents:stage.parents,edges:count,models:bank.length,lexicographic_sha256:root};
  receipt.push(record);stageCallback(record,bank);
 }
 return receipt;
}
function hasTripleMatching(rows){
 for(let a=0;a<rows.length;a++)for(let b=0;b<a;b++)if(!(rows[a]&rows[b]))
  for(let c=0;c<b;c++)if(!((rows[a]|rows[b])&rows[c]))return true;
 return false;
}
function filtered(stages,parts,sha,bankCallback=()=>{}){
 const banks={};
 replay(stages.slice(0,8),sha,(record,bank)=>{if([6,8].includes(record.rank))banks[record.rank]=bank;if(record.rank===8)bankCallback('tri8',bank);});
 const receipts=[];
 for(const part of parts){
  const crossed=part.stage==='quad7';
  const parents=crossed?banks[6]:banks[8].filter(p=>!hasTripleMatching(p));
  const parentHash=sha(parents.map(p=>p.join(' ')).join('\n')+'\n');
  if(parentHash!==part.parent_sha256||parents.length!==part.parents)throw Error('filtered parent order');
  let sameSize=0,edges=0;const reached=new Map();
  for(const [i,p] of parents.entries()){
   let word=BigInt('0x'+part.words[i]);
   for(const x of expand(p).sort((a,b)=>a-b)){
    if(pop[x] !== (crossed?4:3))continue;
    sameSize++;
    if(crossed ? !p.every(y=>(x&y)!==0) : hasTripleMatching([x,...p]))continue;
    const raw=[x,...p],order=[];
    for(const group of numericGroups(raw,3)){
     const rad=BigInt(factorial[group.length]);order.push(...unrank(group,Number(word%rad)));word/=rad;
    }
    const row=reconstruct(order);if(!regular(row))throw Error('malformed geometry');
    reached.set(row.join(','),row);edges++;
   }
   if(word)throw Error('unused data');
  }
  const bank=[...reached.values()].sort(lex),root=sha(bank.map(p=>p.join(' ')).join('\n')+'\n');
  if(root!==part.root||bank.length!==part.models||sameSize!==part.same_size_candidates||edges!==part.edges)throw Error('filtered census discrepancy');
  bankCallback(part.stage,bank);receipts.push({stage:part.stage,parents:parents.length,parent_sha256:parentHash,same_size_candidates:sameSize,edges,models:bank.length,root});
 }
 return receipts;
}function completed(large) {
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
function checkColorPages(bank,pages,sha) {
 if(pages.length!==Math.ceil(bank.length/16))throw Error('palette page count');
 let assignments=0,intersections=0,ordinary=0,consumed=0;
 const codes=[];
 for(const [page,hex] of pages.entries()){
  let word=BigInt('0x'+hex);
  for(const row of bank.slice(page*16,page*16+16)){
   const blocks=completed(row.slice().sort((a,b)=>a-b)),colors=[];
   const used=Array.from({length:12},(_,c)=>1<<c);
   for(const m of blocks.slice(0,-12)){
    const candidates=[];for(let c=0;c<12;c++)if(!(used[c]&m))candidates.push(c);
    if(!candidates.length)throw Error('no allowed color');
    let i=0;
    while(i+1<candidates.length){const bit=Number(word%2n);word/=2n;consumed++;if(!bit)break;i++;}
    const chosen=candidates[i];colors.push(chosen);used[chosen]|=m;ordinary++;
   }
   for(let c=0;c<12;c++){
    if(blocks[blocks.length-12+c]!==((1<<12)|(1<<c)))throw Error('uncertified spoke');
    colors.push(c);
   }
   assignments+=blocks.length;intersections+=audit(blocks,colors);
   codes.push(colors.slice().reverse().map(c=>c.toString(16)).join(''));
  }
  if(word)throw Error('surplus palette bits');
 }
 return {models:bank.length,ordinary,assignments,intersections,point_pairs:78*bank.length,bits:consumed,physical_color_sha256:sha(codes.join('\n')+'\n')};
}
function verify(input,sha){
 const catalogs={};
 const general=replay(input.general,sha,(r,b)=>{if(r.rank===6)catalogs.six=b;},true);
 const filteredLayers=filtered(input.triples,input.finals,sha,(name,models)=>{catalogs[name]=models});
 const palettes={};
 for(const name of ['six','quad7','tri8','nomatch9'])palettes[name]=checkColorPages(catalogs[name],input.palettes[name],sha);
 if(palettes.six.physical_color_sha256!=='acde3a5f920e25e8f3af10aa11990cc24ffba8d816cd241842fb2cf089195eae')throw Error('six palette digest');
 const totals={};for(const k of ['models','ordinary','assignments','intersections','point_pairs','bits'])totals[k]=Object.values(palettes).reduce((v,x)=>v+x[k],0);
 return {general,filtered_layers:filteredLayers,palettes,totals};
}
const [input,output]=process.argv.slice(2);
const report=verify(JSON.parse(fs.readFileSync(input,'utf8')),x=>crypto.createHash('sha256').update(x).digest('hex'));
fs.writeFileSync(output,JSON.stringify(report,null,2)+'\n');console.log(JSON.stringify(report.totals));
