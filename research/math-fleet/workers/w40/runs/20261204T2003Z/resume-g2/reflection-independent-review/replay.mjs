// Independent replay of the exact 488289-byte candidate; no Lean verdict claimed.
import fs from 'node:fs';
import crypto from 'node:crypto';
function audit(src){
 const ok=(v,msg)=>{if(!v)throw Error(msg)};
 const lines=src.split("\n"), nums=s=>[...s.matchAll(/0x[0-9a-f]+/g)].map(m=>BigInt(m[0]));
 const list=(name,n)=>Array.from({length:n},(_,i)=>nums(lines.find(l=>l.startsWith(`private def ${name}${i} : List Nat :=`))));
 const words=nums(lines.find(l=>l.startsWith("def leafWords :")));
 const routes=nums(lines.find(l=>l.startsWith("def routes :")));
 const nodes=Array.from({length:15},(_,i)=>lines.find(l=>l.startsWith(`def nodes${i} :`)).split("[").at(-1).match(/\d+/g).map(Number)).flat();
 const log2=x=>x.toString(2).length-1;
 const unpack=(w,n)=>{const a=[],mask=(1n<<BigInt(n))-1n;let k=Math.floor(log2(w)/n);for(let i=0;i<k;i++){a.push(Number(w&mask));w>>=BigInt(n)}return a};
 const group=list("group",64).map(g=>g.flatMap(w=>{let x=Number(w&65535n);w>>=16n;let a=[x];while(w>1n&&a.length<32){let k=log2(w&-w),shift=BigInt(k);x+=Number((1n<<shift)+((w>>(shift+1n))&((1n<<shift)-1n)));a.push(x);w>>=2n*shift+1n}ok(w===1n,"group sentinel");return a}));
 const rec=list("trees",80).flat(), filters=list("s",60).flat();
 ok(rec.length===1899&&filters.length===1899,"record count");ok(nodes.length===150&&new Set(nodes).size===150,"nodes");
 const combos=(k,lo=0,hi=16)=>{let out=[];function f(a,n){if(a.length===k){out.push(a);return}for(let j=n;j<=hi-(k-a.length);j++)f([...a,j],j+1)}f([],lo);return out};
 const triples=combos(3),pairs=combos(2),rank=new Map(triples.map((t,i)=>[t.join(","),i])),prank=new Map(pairs.map((t,i)=>[t.join(","),i]));
 const t=(a,b,c,s)=>2*rank.get([a,b,c].join(","))+s,aux=(a,b,k,s)=>2*(560+4*prank.get([a,b].join(","))+k)+s;
 const rows=[];for(let [a,b,c,d] of combos(4)){let z=[[a,b,c],[a,b,d],[a,c,d],[b,c,d]];for(let sl of [[0,1,2],[0,1,3],[0,2,3],[1,2,3]])for(let s=0;s<2;s++)rows.push(sl.map((x,j)=>t(...z[x],j===1?s:1-s)))}
 for(let [a,b,c,d,e] of combos(5))rows.push([t(a,b,c,0),t(b,c,d,0),t(c,d,e,0)]);
 for(let [a,b,c,d,e,f] of combos(6))rows.push([t(a,b,c,1),t(b,c,d,1),t(c,d,e,1),t(d,e,f,1)]);
 for(let [a,b] of pairs){rows.push([aux(a,b,0,0),aux(a,b,1,0)],[aux(a,b,2,0),aux(a,b,3,0)]);
 for(let [x,y] of combos(2,a+1,b)){rows.push([t(a,x,y,0),t(x,y,b,0),aux(a,b,0,1)],[t(a,x,y,1),t(x,y,b,1),aux(a,b,1,1)])}
 for(let x=a+1;x<b;x++)rows.push([t(a,x,b,0),aux(a,b,2,1)]);
 for(let [x,y,z] of combos(3,a+1,b))rows.push([t(a,x,y,1),t(x,y,z,1),t(y,z,b,1),aux(a,b,3,1)])}
 ok(rows.length===35744,"geometry rows");rows.push([t(6,7,8,0)],[t(7,8,9,0)],[t(5,6,7,1)],[t(8,9,10,1)]);
 const bit=Array.from({length:2080},(_,i)=>1n<<BigInt(i));
 const masks=rows.map((r,i)=>{ok(r.every(x=>Number.isInteger(x)&&x>=0&&x<2080)&&new Set(r).size===r.length,"bad row "+i);return r.reduce((m,x)=>m|bit[x],0n)});
 const cube=n=>unpack(words[n],13).map(w=>[(w>>9)&15,(w>>5)&15,(w>>1)&15,w&1]);
 const reverse=([a,b,c,s])=>[15-c,15-b,15-a,s];
 const cb=new Map(nodes.map(n=>[n,cube(n)]));
 const pairList=rec.map(e=>[Number(e&511n),Number((e>>9n)&511n)]);
 let incompatible=0,matched=0;const used=new Set;
 for(let a of nodes)for(let b of nodes){const p=cb.get(a),q=cb.get(b).map(reverse);if(p.some(x=>q.some(y=>x[0]===y[0]&&x[1]===y[1]&&x[2]===y[2]&&x[3]!==y[3]))){incompatible++;continue}let lo=Math.min(a,b),hi=Math.max(a,b),r=routes[lo],idx=unpack(r>>11n,9).indexOf(hi);ok(idx>=0,"missing route");let i=Number(r&2047n)+idx,ab=pairList[i];ok(ab&&Math.min(...ab)===lo&&Math.max(...ab)===hi,"route mismatch");used.add(i);matched++}
 ok(used.size===1899,"unused record");
 const select=(g,w)=>{if(w===0n)return g;let m=w>>3n,len=log2(m),kind=Number(w&7n);ok(len>0,"empty mask");return g.filter((id,j)=>{let x=kind===0?Math.floor(j*len/g.length):kind===1?j%len:kind===2?id%len:kind===3?((id*40503+16911)&65535)%len:((id*32483)^((id*32483)>>>13))%len;return ((m>>BigInt(x))&1n)===1n})};
 function parse(w){ok(w>1n,"tree sentinel");if(!(w&1n))return [null,w>>1n];const v=Number((w>>2n)&1023n)-1,s=1-Number((w>>1n)&1n);ok(v>=0&&v<1040,"pivot");let [y,r]=parse(w>>12n),[n,z]=parse(r);return [[2*v+s,y,n],z]}
 function baseline(ids,root,initial){let scan=0,units=0,closed=0,splits=0,pruned=0,rounds=0;
 function run(m,tree){let leaf=tree===null,steps=leaf?24:1;
 for(let r=0;r<steps;r++){rounds++;let prev=m;for(let id of ids){scan++;let free=masks[id]&~m;if(!free){closed++;if(!leaf)pruned++;return true}if(!(free&(free-1n))){let l=log2(free)^1;if(!(m&bit[l])){m|=bit[l];units++}}}if(m===prev)break}
 if(leaf)return false;splits++;return run(m|bit[tree[0]^1],tree[1])&&run(m|bit[tree[0]],tree[2])}
 return {pass:run(initial,root),scan,units,closed,splits,pruned,rounds}}
 // Inference using occurrence lists, live counts, and a reversible assignment trail.
 // Each emitted reason is independently checked against the original clause mask.
 function event(ids,root,given){
  const occ=Array.from({length:2080},()=>[]),count=new Uint8Array(ids.length),known=new Uint8Array(2080),trail=[];
  let board=0n,visits=0,queuePops=0,units=0,closed=0,splits=0,pruned=0;
  for(let j=0;j<ids.length;j++){const c=rows[ids[j]];count[j]=c.length;for(const l of c)occ[l].push(j)}
  function mark(l,q){if(known[l])return;known[l]=1;board|=bit[l];trail.push(l);for(const j of occ[l]){visits++;count[j]--;if(count[j]<=1)q.push(j)}}
  function undo(n){while(trail.length>n){const l=trail.pop();known[l]=0;board^=bit[l];for(const j of occ[l])count[j]++}}
  let q=[];for(let j=0;j<ids.length;j++)if(count[j]<=1)q.push(j);for(const l of given)mark(l,q);
  function run(tree,q){for(let i=0;i<q.length;i++){const j=q[i],id=ids[j];queuePops++;const free=masks[id]&~board;
    if(count[j]===0){ok(free===0n,"invalid conflict");closed++;if(tree!==null)pruned++;return true}
    if(count[j]!==1)continue;ok(free!==0n&&!(free&(free-1n)),"invalid unit");const l=rows[id].find(x=>!known[x]);ok(l!==undefined&&free===bit[l],"invalid unit literal");if(!known[l^1]){units++;mark(l^1,q)}
   }
   if(tree===null)return false;splits++;const n=trail.length;let y=[];mark(tree[0]^1,y);if(!run(tree[1],y))return false;undo(n);let z=[];mark(tree[0],z);let result=run(tree[2],z);undo(n);return result}
  return {pass:run(root,q),visits,queuePops,units,closed,splits,pruned};
 }
 let cases=[];
 for(let i=0;i<rec.length;i++){let e=rec[i],g=Number((e>>18n)&63n),ids=select(group[g],filters[i]);ok(ids.every(x=>x<rows.length),"invalid rule "+i);let [tree,tail]=parse(e>>24n);ok(tail===1n,"trailing tree");let [a,b]=pairList[i],given=[...cb.get(a),...cb.get(b).map(reverse)].map(([a,b,c,s])=>t(a,b,c,1-s));let initial=given.reduce((m,l)=>m|bit[l],0n);
 let scan=baseline(ids,tree,initial),fast=event(ids,tree,given);ok(scan.pass,"baseline "+i);ok(fast.pass,"event "+i);cases.push({i,ids:ids.length,scan,fast})}
 const total=(k,fields)=>Object.fromEntries(fields.map(x=>[x,cases.reduce((n,r)=>n+r[k][x],0)]));
 const blockCosts=Array.from({length:80},(_,i)=>cases.slice(i*24,i*24+24).reduce((s,x)=>s+x.scan.scan,0));
 // Contiguous balanced block boundaries, leaving record indexing unchanged.
 const bounds=[0];let load=0;const cap=1800000;
 for(let c of cases){if(load&&load+c.scan.scan>cap){bounds.push(c.i);load=0}load+=c.scan.scan}bounds.push(cases.length);
 const balanced=bounds.slice(1).map((b,i)=>cases.slice(bounds[i],b).reduce((s,c)=>s+c.scan.scan,0));
 return {cells:rec.length,ordered_pairs:{incompatible,matched},rows:rows.length,
 scan:total("scan",["scan","units","closed","splits","pruned","rounds"]),event:total("fast",["visits","queuePops","units","closed","splits","pruned"]),blockCosts,balanced:{cap,bounds,loads:balanced},cases};
}
const bytes=fs.readFileSync(process.argv[2]);
const digest=crypto.createHash('sha256').update(bytes).digest('hex');
if(digest!=='b0e4327035fcfddcfa8090a0488ecaa4453b6e12b4ee3830331eac9ba7434d63')throw Error('wrong source digest');
console.log(JSON.stringify(audit(bytes.toString('utf8')),null,2));
