import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import assert from 'node:assert/strict';
const digestASCII=s=>createHash('sha256').update(s,'ascii').digest('hex');
const pop=new Uint8Array(4096);for(let i=1;i<4096;i++)pop[i]=1+pop[i&(i-1)];
function lexs(a,b){const common=Math.min(a.length,b.length);for(let i=0;i<common;i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length}
function score(order,width){const columns=Array(width).fill(0);for(let i=0;i<order.length;i++)for(let v=0;v<width;v++)if(order[i]&(1<<v))columns[v]|=1<<i;return columns.sort((a,b)=>a-b)}
function orbit(rows){
 const n=rows.length, support=rows.reduce((x,y)=>x|y,0),w=32-Math.clz32(support),inc=Array.from({length:w},(_,v)=>rows.flatMap((x,i)=>x&(1<<v)?[i]:[])),pts=rows.map(m=>Array.from({length:w},(_,v)=>v).filter(v=>m&(1<<v)));
 const rank=xs=>{const ordered=[...new Set(xs)].sort();return xs.map(x=>ordered.indexOf(x))};
 let rc=rows.map(()=>0),sc=inc.map(()=>0),prev=0;
 for(let fuel=0;fuel<25;fuel++){
  rc=rank(rc.map((r,i)=>r+':'+pts[i].map(v=>sc[v]).sort((a,b)=>a-b).join(',')));
  sc=rank(sc.map((r,v)=>r+':'+inc[v].map(i=>rc[i]).sort((a,b)=>a-b).join(',')));
  const count=new Set(rc).size+new Set(sc).size;if(count===prev)break;prev=count;
 }
 const groups=[...new Set(rc)].sort((a,b)=>a-b).map(c=>rows.filter((_,i)=>rc[i]===c));
 const orders=(arr)=>{if(!arr.length)return [[]];const [h,...t]=arr;return orders(t).flatMap(o=>Array.from({length:o.length+1},(_,i)=>[...o.slice(0,i),h,...o.slice(i)]))};
 let best,chosen;
 function choose(j,prefix){if(j===groups.length){const s=score(prefix,w);if(!best||lexs(s,best)<=0){best=s;chosen=prefix}return}for(const part of orders(groups[j]))choose(j+1,[...prefix,...part]);}
 choose(0,[]);if([...chosen].sort((a,b)=>a-b).join()!==[...rows].sort((a,b)=>a-b).join())throw Error('row permutation failed');
 const target=chosen.map((_,i)=>best.reduce((m,key,v)=>m|(((key>>>i)&1)<<v),0));
 if(Math.max(0,...rows)>=(1<<w))throw Error('model exceeds width');return target;
}
function expand(rows){
 const support=rows.reduce((a,b)=>a|b,0),w=32-Math.clz32(support),min=Math.max(3,...rows.map(m=>pop[m])),loss=rows.reduce((s,m)=>s+pop[m]*(pop[m]-1)/2-1,0),seen=new Set(),sites=[];
 for(let v=0;v<w;v++){let key=0;for(let i=0;i<rows.length;i++)if(rows[i]&(1<<v))key|=1<<i;if(!key||seen.has(key))continue;seen.add(key);sites.push([key,v])}
 const chosen=[[0,0,0]];for(const [key,v]of sites){const length=chosen.length;for(let i=0;i<length;i++){const [type,mask,size]=chosen[i];if(size<5&&!(key&type))chosen.push([type|key,mask|(1<<v),size+1]);}}
 const x=[];for(const [type,mask,old]of chosen)for(let n=Math.max(min,old);n<=5;n++){const fresh=n-old;if(w+fresh<=12&&loss+n*(n-1)/2-1<=23)x.push(mask|(((1<<fresh)-1)<<w))}return x;
}
function guess(p){
 if(p.length<6)return false;const loss=p.reduce((s,m)=>s+pop[m]*(pop[m]-1)/2-1,0),min=Math.max(3,...p.map(m=>pop[m])),cap=Math.min(11-p.length,Math.floor((23-loss)/(min*(min-1)/2-1))),k=5-cap;
 if(k<=0)return false;
 const sorted=[...p].sort((a,b)=>p.filter(m=>m!==b&&(m&b)).length-p.filter(m=>m!==a&&(m&a)).length);
 function assign(n,used,occupied){if(n===sorted.length)return true;const m=sorted[n];for(let c=0;c<Math.min(used+1,k);c++){const bit=BigInt(m)<<BigInt(12*c);if(!(occupied&bit)&&assign(n+1,Math.max(used,c+1),occupied|bit))return true}return false}
 return assign(0,0,0n);
}
function regular(rows){const support=rows.reduce((a,b)=>a|b,0);return new Set(rows).size===rows.length&&support<4096&&((support+1)&support)===0}
function advance(source){const all=[];let cut=0,edges=0;
 for(const p of source){if(!regular(p))throw Error('unpacked computed input');if(guess(p)){cut++;continue}for(const x of expand(p)){const candidate=orbit([x,...p]);if(!regular(candidate))throw Error('unpacked computed child');all.push(candidate);edges++}}
 all.sort(lexs);const rows=all.filter((r,i)=>!i||lexs(all[i-1],r)!==0);return {rows,cut,edges};
}
const PRIOR=Array.from({length:48},(_,n)=>Array.from({length:12},(_,i)=>([1,7,5,11][n%4]*i+Math.floor(n/4))%12));PRIOR.push([10,1,7,5,6,8,9,3,2,0,11,4]); const POPCNT=pop;
function directPhysicalWord(p){
 const rows=[...p].sort((a,b)=>a-b);
 for(let i=0;i<12;i++)for(let j=0;j<i;j++){const pair=(1<<i)|(1<<j);if(!p.some(m=>(m&pair)===pair))rows.push(pair)}
 const priorities=PRIOR;
 const n=rows.length;
 for(let pass=0;pass<priorities.length;pass++){const occ=new Int8Array(n);occ.fill(-1);const dom=new Uint16Array(n),sizes=new Uint8Array(n);
 for(let i=0;i<n;i++){dom[i]=4095^rows[i];sizes[i]=POPCNT[dom[i]]}
 let failed=false;
 for(let step=0;step<n;step++){
  let pick=-1,minimum=20;for(let j=0;j<n;j++)if(occ[j]<0 && sizes[j]<minimum){pick=j;minimum=sizes[j]}
  if(minimum===0){failed=true;break}
  const color=priorities[pass].find(c=>dom[pick]&(1<<c)),bit=1<<color;occ[pick]=color;
  for(let j=0;j<n;j++)if(occ[j]<0&&(rows[j]&rows[pick])&&(dom[j]&bit)){dom[j]^=bit;sizes[j]--}
 }
 if(failed)continue;
 const used=Array.from({length:12},(_,i)=>4096|(1<<i));
 for(let j=0;j<n;j++){const c=occ[j];if(c<0||c>=12||(used[c]&rows[j]))throw Error("bad direct greedy coloring");used[c]|=rows[j];}
 const byMask=new Map(rows.map((m,i)=>[m,occ[i]]));
 const raw=[...p,...rows.slice(p.length),...Array.from({length:12},(_,i)=>4096+(1<<i))];
 const labels=raw.map(m=>(m&4096)?31-Math.clz32(m&4095):byMask.get(m));
 const word=labels.reduceRight((a,c)=>16n*a+BigInt(c),0n);
 let test=word;const occupied=Array(12).fill(0);for(const m of raw){const c=Number(test%16n);test/=16n;if(c>=12||(occupied[c]&m))throw Error("raw palette conflict");occupied[c]|=m}
 if(test!==0n)throw Error("extra digits");return [pass,word.toString(),raw.length];
 }
 return null;
}

function tri(p){for(let i=2;i<p.length;i++)for(let j=1;j<i;j++)if(!(p[i]&p[j]))for(let k=0;k<j;k++)if(!((p[i]|p[j])&p[k]))return true;return false}
function unique(next){next.sort(lexs);const rows=next.filter((p,i)=>i===0||lexs(next[i-1],p)!==0);if(!rows.every(regular))throw Error("bad representative");return rows}
function hashRows(rows){return digestASCII(rows.map(r=>r.join(" ")).join("\n")+"\n")}
function paint(rows){let labels=0;const orders=Array(49).fill(0),words=[];for(const r of rows){
 const result=directPhysicalWord(r);if(!result)throw Error("no coloring");orders[result[0]]++;words.push(result[1]);labels+=result[2];
 }return {labels,orders,sha256:digestASCII(JSON.stringify(words))}}
function grow(source,filter){const next=[];for(const p of source)for(const x of expand(p))if(filter(p,x))next.push(orbit([x,...p]));return {raw:next.length,rows:unique(next)}}
const measure=(step,colors)=>({rows:step.rows.length,raw:step.raw,sha256:hashRows(step.rows),...(colors?{palettes:paint(step.rows)}:{})});
const general=[],triples=[];let rows=[[]];for(let k=1;k<=6;k++){const step=grow(rows,()=>true);general.push(measure(step,k===6));rows=step.rows;}
rows=[[]];let crossed;for(let k=1;k<=8;k++){const step=grow(rows,(p,x)=>pop[x]===3);triples.push(measure(step,k===8));rows=step.rows;
 if(k===6){const cross=grow(rows,(p,x)=>pop[x]===4&&p.every(m=>(x&m)!==0));crossed=measure(cross,true);}
}
const parents=rows.filter(p=>!tri(p));let eligible=0;
const ninth=grow(parents,(p,x)=>{if(pop[x]!==3)return false;eligible++;return !tri([x,...p]);});
const restricted={parents:parents.length,eligible,...measure(ninth,true)};
const total=general[5].rows+triples[7].rows+crossed.rows+restricted.rows;
const lineAssignments=general[5].palettes.labels+triples[7].palettes.labels+crossed.palettes.labels+restricted.palettes.labels;
if(total!==11607||lineAssignments!==703890)throw Error("unexpected total");
const computed={general,triples,crossed,restricted,total,lineAssignments};

assert.deepEqual(computed,JSON.parse(readFileSync(new URL("./numerical.json",import.meta.url),"utf8")));
console.log(JSON.stringify(computed,null,2));
