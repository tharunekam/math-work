// Replay source parser adapted from reflection-independent-review/replay.mjs at d0598f3.
import fs from 'node:fs';
import crypto from 'node:crypto';
const SOURCE_BLOB="d766f0408299f2ace915ce622061f7052f39b72c";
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

 // Reason-cone extraction: each reason records a clause made unit by earlier
 // falsifications. Its backward closure preserves every actual terminal.
 const allIds=rec.map((e,i)=>select(group[Number((e>>18n)&63n)],filters[i]));
 const freq=new Int32Array(rows.length);for(const ids of allIds)for(const id of ids)freq[id]++;
 function cone(ids,root,given,order) {
  const hash=x=>Math.imul(x^12345,0x9e3779b1)>>>0;
  const cmp=[(a,b)=>a-b,(a,b)=>b-a,(a,b)=>rows[a].length-rows[b].length||a-b,(a,b)=>rows[a].length-rows[b].length||b-a,(a,b)=>freq[a]-freq[b]||a-b,(a,b)=>freq[b]-freq[a]||a-b,(a,b)=>hash(a)-hash(b),(a,b)=>rows[a].length-rows[b].length||freq[a]-freq[b]||a-b][order];
  ids=ids.slice().sort(cmp);
  const occ=Array.from({length:2080},()=>[]),cnt=new Uint8Array(ids.length),known=new Uint8Array(2080),why=new Int32Array(2080),trail=[],core=new Set();
  why.fill(-2);let closed=0,splits=0,units=0;
  for(let j=0;j<ids.length;j++){cnt[j]=rows[ids[j]].length;for(const l of rows[ids[j]])occ[l].push(j)}
  function mark(l,reason,q){if(known[l])return;known[l]=1;why[l]=reason;trail.push(l);for(const j of occ[l])if(--cnt[j]<=1)q.push(j)}
  function undo(n){while(trail.length>n){const l=trail.pop();known[l]=0;why[l]=-2;for(const j of occ[l])cnt[j]++}}
  function trace(id){const seen=new Set(),stack=rows[id].slice();core.add(id);
   while(stack.length){let l=stack.pop();ok(known[l]&&why[l]!==-2,"unjustified falsification");if(seen.has(l))continue;seen.add(l);
    let r=why[l];if(r<0)continue;ok(rows[r].includes(l^1),"reason misses pivot");core.add(r);
    for(const u of rows[r])if(u!==(l^1))stack.push(u);
   }}
  function run(tree,q){for(let i=0;i<q.length;i++){const j=q[i],id=ids[j];
   if(cnt[j]===0){ok(rows[id].every(l=>known[l]),"bad terminal");trace(id);closed++;return true}
   if(cnt[j]!==1)continue;const free=rows[id].filter(l=>!known[l]);ok(free.length===1,"bad unit");if(!known[free[0]^1]){units++;mark(free[0]^1,id,q)}}
   if(tree===null)return false;splits++;let n=trail.length,y=[];mark(tree[0]^1,-1,y);if(!run(tree[1],y))return false;undo(n);let z=[];mark(tree[0],-1,z);let pass=run(tree[2],z);undo(n);return pass}
  let q=[];for(let j=0;j<ids.length;j++)if(cnt[j]<=1)q.push(j);for(const l of given)mark(l,-1,q);
  return {pass:run(root,q),ids:[...core].sort((a,b)=>a-b),closed,splits,units};
 }
 // Independent checker: construct an injective local variable rank and
 // saturate only local bit masks. This is a different representation and
 // does not use any reason traces, counts, or assignment undo operations.
 function verify(ids,tree,given){let rounds=0,checks=0,terminals=0;
  const vars=new Set(given.map(l=>l>>1));for(const id of ids)for(const l of rows[id])vars.add(l>>1);
  function add(t){if(t===null)return;vars.add(t[0]>>1);add(t[1]);add(t[2])}add(tree);
  const rank=[...vars].sort((a,b)=>a-b),rev=new Map(rank.map((v,i)=>[v,i]));
  const enc=l=>2*rev.get(l>>1)+(l&1),dec=l=>2*rank[l>>1]+(l&1);
  const powers=Array.from({length:2*rank.length},(_,i)=>1n<<BigInt(i));
  for(let i=0;i<2*rank.length;i++)ok(enc(dec(i))===i&&(enc(dec(i)^1)===(i^1)),"rank inverse");
  const bs=l=>{let x=enc(l);ok(dec(x)===l,"physical rank");return powers[x]};
  const local=ids.map(id=>rows[id].reduce((m,l)=>m|bs(l),0n));
  const initial=given.reduce((m,l)=>m|bs(l),0n);
  function go(t,m){while(true){rounds++;let prior=m;
   for(const row of local){checks++;let free=row&~m;if(!free){terminals++;return true}if(!(free&(free-1n)))m|=powers[log2(free)^1]}
   if(m===prior)break}
   return t!==null&&go(t[1],m|bs(t[0]^1))&&go(t[2],m|bs(t[0]))}
  return {pass:go(tree,initial),rounds,checks,terminals,variables:rank.length,rank};
 }
 let cases=[],orders=Array(8).fill(0),initialMemberships=0;
 for(let i=0;i<rec.length;i++){let e=rec[i],ids=allIds[i];let [tree,tail]=parse(e>>24n);ok(tail===1n,"trailing tree");let [a,b]=pairList[i],given=[...cb.get(a),...cb.get(b).map(reverse)].map(([a,b,c,s])=>t(a,b,c,1-s));
  initialMemberships+=ids.length;let opts=Array.from({length:8},(_,order)=>{let c=cone(ids,tree,given,order);ok(c.pass,"cone "+i);return {...c,order}});
  opts.sort((a,b)=>a.ids.length-b.ids.length||a.units-b.units||a.order-b.order);let best=opts[0];orders[best.order]++;
  let passes=0;while(true){let next=cone(best.ids,tree,given,best.order);ok(next.pass,"reduced cone "+i);if(next.ids.length>=best.ids.length)break;best={...next,order:best.order};passes++}
  let verified=verify(best.ids,tree,given);ok(verified.pass,"independent replay "+i);
  cases.push({i,a,b,original:ids.length,core:best.ids,order:best.order,passes,units:best.units,terminal:verified.terminals,checks:verified.checks,rounds:verified.rounds,variables:verified.variables});
 }
 const sum=(fn)=>cases.reduce((a,c)=>a+fn(c),0);
 const sorted=cases.map(c=>c.variables).sort((a,b)=>a-b);
 return {scope:"Backward reason-cone extraction from the exact reflected candidate; independent exhaustive local-rank bitmask replay. Numerical verification only.",source_blob:SOURCE_BLOB,cells:cases.length,ordered_pairs:{incompatible,matched},input_memberships:initialMemberships,output_memberships:sum(c=>c.core.length),order_histogram:orders,extra_shrink_passes:sum(c=>c.passes),terminal_conflicts:sum(c=>c.terminal),mask_checks:sum(c=>c.checks),rounds:sum(c=>c.rounds),largest_core:Math.max(...cases.map(c=>c.core.length)),variables:{global:1040,min:sorted[0],median:sorted[Math.floor(sorted.length/2)],p95:sorted[Math.floor(sorted.length*.95)],max:sorted.at(-1),sum:sum(c=>c.variables)},cases};
}

const bytes=fs.readFileSync(process.argv[2]);
if(crypto.createHash('sha256').update(bytes).digest('hex')!=='b0e4327035fcfddcfa8090a0488ecaa4453b6e12b4ee3830331eac9ba7434d63')throw Error('wrong source digest');
console.log(JSON.stringify(audit(bytes.toString('utf8')),null,2));
