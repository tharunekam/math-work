import {readFileSync,writeFileSync} from "node:fs";
import {fileURLToPath} from "node:url";
import {dirname,resolve} from "node:path";
import {createHash} from "node:crypto";

function edges(n) {
  const out = [];
  for (let i=0; i<n; i++) for (let j=i+1; j<n; j++) out.push([i,j]);
  return out;
}
function index(n,a,b) {
  if (a>b) [a,b]=[b,a];
  return a*(2*n-1-a)/2+b-a-1;
}
function permutations(n) {
  const out=[];
  function walk(p) {
    if (p.length===n) { out.push(p); return; }
    for (let a=0; a<n; a++) if (!p.includes(a)) walk([...p,a]);
  }
  walk([]); return out;
}
function normalized(colours,marked=false) {
  const map=new Map;
  return colours.map(c => {
    if (marked && c===3) return 3;
    if (!map.has(c)) map.set(c,map.size);
    return map.get(c);
  }).join('');
}
function graphType(n,edges) {
  const g=Array.from({length:n},()=>[]);
  for (const [a,b] of edges) { g[a].push(b); g[b].push(a); }
  const seen=new Set, parts=[];
  for (let i=0; i<n; i++) if(!seen.has(i)) {
    const queue=[i], component=[];
    while(queue.length) {
      const a=queue.pop(); if(seen.has(a)) continue;
      seen.add(a); component.push(g[a].length); queue.push(...g[a]);
    }
    parts.push(component.sort().join(''));
  }
  return parts.sort().join('/');
}
const E=Array.from({length:11},(_,i)=>edges(i));
const S6=permutations(6), S7=permutations(7);
const faces={};
for (let n=6;n<=10;n++) {
  faces[n]=[];
  for(let mask=0;mask<1<<n;mask++) {
    const sites=Array.from({length:n},(_,i)=>i).filter(i=>mask>>i&1);
    if(sites.length===6) faces[n].push({sites,slots:E[6].map(([a,b])=>index(n,sites[a],sites[b]))});
  }
}
function allSix(retained) {
  const keys=new Set;
  for(const p of S6) {
    const slots=E[6].map(([a,b])=>index(6,p[a],p[b]));
    for(const s of retained) {
      const w=normalized(slots.map(j=>+s.w[j]));
      keys.add(parseInt(w,4));
    }
  }
  if(keys.size!==47306) throw Error('Unexpected six-site orbit inventory');
  return keys;
}
function obstruction(w,n,bank,checkCircles=true) {
  const d=(a,b)=>w[index(n,a,b)];
  for(let a=0;checkCircles&&a<n;a++) for(let b=a+1;b<n;b++) {
    let singles=0,doubles=0;
    for(let c=0;c<n;c++) if(c!==a&&c!==b) {
      const x=d(a,c),y=d(b,c), bit=1<<(5*x+y);
      if(doubles&bit) return {kind:'circles',centres:[a,b],colours:[x,y],
        sites:Array.from({length:n},(_,i)=>i).filter(i=>i!==a&&i!==b&&d(a,i)===x&&d(b,i)===y).slice(0,3)};
      doubles|=singles&bit; singles|=bit;
    }
  }
  for(const {sites,slots} of faces[n]) {
    let names=0x7fff,next=0,word=0;
    for(const pos of slots) {
      const c=w[pos]; let t=names>>(3*c)&7;
      if(t===7) {t=next++; if(next===5)break; names=names&~(7<<(3*c))|t<<(3*c);}
      word=4*word+t;
    }
    if(next<=4&&!bank.has(word)) return {kind:'missing-six',sites,word};
  }
  return null;
}
function tenEightSpokes(raw) {
const models=raw.trim().split('\n').map(l=>{const[id,k,n,w]=l.split(/\s+/);return {id:+id,flag:k,n:+n,w}});
const bank=allSix(models.filter(r=>r.n===6&&r.flag==='K'));
const all=[];
for(const root of models.filter(r=>r.n===8&&r.flag==='K')){
 const old=[...root.w].map(Number),slots=Array.from({length:8},()=>[]),busy=[];
 for(let set=1;set<256;set++){
  const S=Array.from({length:8},(_,i)=>i).filter(i=>set>>i&1);if(S.length!==5)continue;
  const small=E[6].map(([i,j])=>j===5?-(i+1):old[index(8,S[i],S[j])]),permit=new Uint8Array(3125);
  for(let v=0;v<3125;v++){
   const spoke=Array.from({length:5},(_,i)=>Math.floor(v/5**i)%5);
   let names=0x7fff,next=0,t=0;
   for(const e of small){
    const c=e<0?spoke[-e-1]:e;let k=names>>(c*3)&7;
    if(k===7){k=next++;if(k===4)break;names=(names&~(7<<(3*c)))|(k<<(3*c))}t=4*t+k;
   }
   permit[v]=next>4||bank.has(t);
  }
  slots[S[4]].push([S,permit]);
 }
 const accepted=[],v=Array(8).fill(0);
 function search(j,code){
  if(j===8){
   const w=E[9].map(([a,b])=>b===8?v[a]:old[index(8,a,b)]);
   for(let a=0;a<9;a++)for(let b=a+1;b<9;b++){
    let one=0,two=0;for(let c=0;c<9;c++)if(c!==a&&c!==b){
      const bit=1<<(5*w[index(9,a,c)]+w[index(9,b,c)]);if(two&bit)return;
      two|=one&bit;one|=bit;
    }
   }
   accepted.push(code);return;
  }
  for(let c=0;c<5;c++){
   v[j]=c;let good=true;
   for(const [s,t]of slots[j]){
    const p=v[s[0]]+5*(v[s[1]]+5*(v[s[2]]+5*(v[s[3]]+5*v[s[4]])));
    if(!t[p]){good=false;break}
   }
   if(good)search(j+1,code+c*5**j);
  }
 }
 search(0,0);all.push({id:root.id,word:root.w,spokes:accepted});
}
return all;
}
function tenEightQuantities(all) {
 const plans=[];
 const freq=w=>{const h=[0,0,0,0,0];for(const c of w)h[c]++;return h};
 for(const root of all){
  const base=freq([...root.word].map(Number)),m=new Map;
  for(const s of root.spokes){
   const v=Array.from({length:8},(_,i)=>Math.floor(s/5**i)%5),h=freq(v),key=h.join('');
   if(!m.has(key))m.set(key,{h,rows:[]});m.get(key).rows.push(s);
  }
  const blocks=[...m.values()],pairs=[];let total=0;
  for(let i=0;i<blocks.length;i++)for(let j=i;j<blocks.length;j++){
   const a=blocks[i],b=blocks[j],allowed=[];
   for(let c=0;c<5;c++){
    const h=base.map((p,t)=>p+a.h[t]+b.h[t]+(t===c));
    if(h[4]<1||h[4]>6||h.filter(x=>x>=11).length<3)continue;
    if(h.some(x=>x===0))continue;
    const small=h.filter(x=>x<=10);
    if(small.length!==2||Math.min(...small)!==h[4])continue;
    allowed.push(c);
   }
   if(allowed.length){pairs.push([i,j,allowed]);total+=allowed.length*(i===j?a.rows.length*(a.rows.length+1)/2:a.rows.length*b.rows.length);}
  }
  plans.push({root:root.id,old:root.word,blocks,pairs,total});
 }
 return plans;
}
function tenEightPairs(raw,plans){
 const rows=raw.trim().split('\n').map(l=>{const[id,k,n,w]=l.split(/\s+/);return{id:+id,kind:k,n:+n,w}}),bank=allSix(rows.filter(s=>s.kind==='K'&&s.n===6));
 const proof=[];
 for(const g of plans){
  const step={id:g.root,checked:0,circles:0,missing_six:0,survivors:[]},old=[...g.old].map(Number);
  for(const [i,j,hues]of g.pairs){
   const A=g.blocks[i].rows,B=g.blocks[j].rows;
   for(let s=0;s<A.length;s++)for(let t=(i===j?s:0);t<B.length;t++)for(const c of hues){
    const x=A[s],y=B[t],w=E[10].map(([a,b])=>b<8?old[index(8,a,b)]:a===8?c:Math.floor((b===8?x:y)/5**a)%5);
    const r=obstruction(w,10,bank);
    step.checked++;
    if(!r)step.survivors.push([x,y,c,w.join('')]);else if(r.kind==='circles')step.circles++;else step.missing_six++;
   }
  }
  if(step.checked!==g.total)throw Error('size');
  proof.push(step);
 }
 return proof;
}
function inducedCensus(raw,witnesses) {
const M=raw.trim().split('\n').map(line=>{const [id,f,n,w]=line.split(/\s+/);return{id:+id,f,n:+n,w:[...w].map(Number)}});
const edgeIndex=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-1-i)/2+j-i-1};
const listEdges=n=>{const v=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)v.push([i,j]);return v};
function perms(a){if(!a.length)return [[]];return a.flatMap((x,i)=>perms(a.filter((_,j)=>i!==j)).map(p=>[x,...p]))}
const H=perms([0,1,2,3]),kept={},memo={},sets={};
for(const n of [4,5,6,7,8,9]){
 const old=M.filter(r=>r.n===n&&r.f==='K'),lookup=new Map,E=listEdges(n);
 function chart(w){
  const v=Array.from({length:n},()=>[0,0,0,0]),used=[0,0,0,0];for(let i=0;i<E.length;i++){const[a,b]=E[i],c=w[i];v[a][c]++;v[b][c]++;used[c]++;}
  const k=v.map(x=>x.join('.'));return {stats:used.join('.')+'/'+[...k].sort().join(','),row:k};
 }
 for(const r of old)for(const h of H){
  const w=r.w.map(c=>h[c]),t=chart(w),v=lookup.get(t.stats)??[];v.push({id:r.id,w,row:t.row});lookup.set(t.stats,v);
 }
 function exists(w){
  const t=chart(w),options=lookup.get(t.stats)??[];
  for(const g of options){
   const dom=t.row.map(h=>g.row.flatMap((z,i)=>z===h?[i]:[])),order=Array.from({length:n},(_,i)=>i).sort((i,j)=>dom[i].length-dom[j].length);
   const used=new Set,map=Array(n).fill(-1);
   function go(i){
    if(i===n)return true;
    const a=order[i];for(const z of dom[a]){if(used.has(z))continue;
     let good=true;for(let k=0;k<i;k++){const b=order[k];if(w[edgeIndex(n,a,b)]!==g.w[edgeIndex(n,z,map[b])]){good=false;break}}
     if(good){used.add(z);map[a]=z;if(go(i+1))return true;used.delete(z);map[a]=-1}
    }
    return false;
   }
   if(go(0))return true;
  }
  return false;
 }
 kept[n]=exists;memo[n]=new Map;sets[n]=[];
 for(let mask=1;mask<1024;mask++){const s=Array.from({length:10},(_,i)=>i).filter(i=>mask>>i&1);if(s.length===n)sets[n].push([s,E.map(([i,j])=>edgeIndex(10,s[i],s[j]))]);}
}
const out=[];
for(const r of witnesses){
 const missing={},left=[];
 for(const [x,y,c,w0] of r.survivors){const w=[...w0].map(Number);let hit=false;
  outer:for(const n of [4,5,7,8,9])for(const [s,bits]of sets[n]){
   const v=bits.map(i=>w[i]),hh=[...new Set(v)];if(hh.length>4)continue;
   const norm=v.map(a=>hh.indexOf(a)),k=norm.join('');
   if(!memo[n].has(k))memo[n].set(k,kept[n](norm));
   if(!memo[n].get(k)){missing[n]=(missing[n]??0)+1;hit=true;break outer}
  }
  if(!hit)left.push([x,y,c,w0]);
 }
 out.push({id:r.id,missing,left});
}
return out;
}
function witnessFive(raw,groups){
 const C=raw,dict=new Map,edges=[];
 for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)edges.push([i,j]);
 function perm(a){return a.length?a.flatMap(x=>perm(a.filter(y=>y!==x)).map(p=>[x,...p])):[[]]}
 const idx=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1},norm=a=>{const h=[...new Set(a)];return [a.map(v=>h.indexOf(v)).join(''),h]};
 for(const caseId of Object.keys(C).map(Number).sort((a,b)=>a-b)){
  const row=C[caseId];if(row.n!==5||new Set(row.pattern).size!==5)continue;
  for(const p of perm([0,1,2,3,4])){
    const[k,h]=norm(edges.map(([a,b])=>row.pattern[idx(5,p[a],p[b])]));
    if(!dict.has(k))dict.set(k,{caseId,site:[0,1,2,3,4].map(x=>p.indexOf(x)),hue:h});
  }
 }
 const out=[];for(const g of groups)for(const [x,y,c,w0] of g.left){
  const w=[...w0].map(Number);let witness=null;
  for(let m=1;m<1024;m++){const t=Array.from({length:10},(_,i)=>i).filter(i=>m>>i&1);if(t.length!==5)continue;
   const [z,h]=norm(edges.map(([a,b])=>w[idx(10,t[a],t[b])])),row=dict.get(z);if(!row)continue;
   const sites=row.site.map(i=>t[i]),hues=row.hue.map((hue,i)=>[hue,h[i]]).sort((a,b)=>a[0]-b[0]).map(z=>z[1]);
   const word=edges.map(([i,j])=>w[idx(10,sites[i],sites[j])]);
   if(word.join('')!==C[row.caseId].pattern.map(r=>hues[r]).join(''))throw Error('wrong witness');
   witness={caseId:row.caseId,sites,hues};break;
  }
  out.push({root:g.id,x,y,c,w:w0,witness});
 }
 return out;
}
function checkIdentities(signed){
 function add(a,b,m=1n){const c=new Map(a);for(const [k,v]of b){const w=(c.get(k)??0n)+m*v;if(w)c.set(k,w);else c.delete(k)}return c}
 function mul(a,b){let c=new Map;for(const [i,x]of a)for(const [j,y]of b){const k=i+j,v=(c.get(k)??0n)+x*y;if(v)c.set(k,v);else c.delete(k)}return c}
 const unit=k=>new Map([[0,BigInt(k)]]),v=k=>new Map([[9**k,1n]]),sub=(a,b)=>add(a,b,-1n),pred=[];
 for(const [id,p]of Object.entries(signed)){
  let left=unit(p.scale),right=new Map;
  const n=p.n;
  function d(i,j){if(i===j)return new Map;if(i>j)[i,j]=[j,i];return v(p.pattern[i*(2*n-i-1)/2+j-i-1])}
  for(const [f,k]of p.product){const t=f.length===1?v(f[0]):sub(v(f[0]),v(f[1]));for(let j=0;j<k;j++)left=mul(left,t)}
  for(const [o,r,c,terms]of p.terms){
   const A=r.map(i=>c.map(j=>sub(add(d(o,i),d(o,j)),d(i,j))));
   const minor=(a,b)=>sub(mul(A[1][a],A[2][b]),mul(A[1][b],A[2][a]));
   const det=add(sub(mul(A[0][0],minor(1,2)),mul(A[0][1],minor(0,2))),mul(A[0][2],minor(0,1)));
   let pco=new Map;for(const [k,e]of terms)pco=add(pco,new Map([[e.reduce((a,x,i)=>a+x*9**i,0),BigInt(k)]]));
   right=add(right,mul(pco,det));
  }
  if(sub(left,right).size)throw Error('False signed polynomial identity '+id);
  pred.push({id:Number(id),minors:p.terms.length,nonzero_terms:left.size});
 }
 return pred;
}
function makeTenTerminal(data,negative){
 const lines=["import PatternRestriction","import Mathlib.Tactic.NormNum","import Mathlib.Tactic.Ring","import Mathlib.Data.Matrix.Notation","","namespace Erdos132.TenEightTerminal","open Erdos132.PlanarGram Erdos132.PatternSoundness Erdos132.PatternRestriction","set_option maxRecDepth 10000","set_option maxHeartbeats 0",""];
 const e=(n,i,j)=>{if(i>j)[i,j]=[j,i];return i*(2*n-i-1)/2+j-i-1},V=v=>'!['+v.join(',')+']';
 const matrix=(w,n)=>V(Array.from({length:n},(_,i)=>V(Array.from({length:n},(_,j)=>i===j?0:w[e(n,i,j)]))));
 function times(items,unit){return items.length?items.join(' * '):unit}
 const pow=(x,p)=>p===1?x:x+' ^ '+p;
 function make(id,q){
  lines.push('def pat'+id+' : Colouring 5 5 := '+matrix(q.pattern,5),'');
  const expr=f=>f.length===1?'(x '+f[0]+')':'(x '+f[0]+' - x '+f[1]+')';
  const factors=q.product.map(([f,p])=>pow(expr(f),p)),left='('+q.scale+' : ℝ) * '+times(factors,'1');
  const det=(o,r,c)=>{
   const d=(i,j)=>i===j?'0':'x '+q.pattern[e(5,i,j)];
   const g=(i,j)=>'('+d(o,r[i])+' + '+d(o,c[j])+' - '+d(r[i],c[j])+')';
   return '('+g(0,0)+' * ('+g(1,1)+' * '+g(2,2)+' - '+g(1,2)+' * '+g(2,1)+') - '+g(0,1)+' * ('+g(1,0)+' * '+g(2,2)+' - '+g(1,2)+' * '+g(2,0)+') + '+g(0,2)+' * ('+g(1,0)+' * '+g(2,1)+' - '+g(1,1)+' * '+g(2,0)+'))';
  };
  const terms=[],expanded=[];
  for(const [o,r,c,p]of q.terms){
   const mult='('+p.map(([v,ex])=>'('+v+' : ℝ)'+ex.map((q,i)=>q?' * '+pow('(x '+i+')',q):'').join('')).join(' + ')+')';
   terms.push('('+mult+',⟨'+o+','+V(r)+','+V(c)+'⟩)');
   expanded.push(mult+' * '+det(o,r,c));
  }
  lines.push('theorem impossible'+id+' : ¬Realizable pat'+id+' := by','  rintro ⟨p,x,pi,xi,edge⟩',
   '  have hits : ∀c : Fin 5,∃i j : Fin 5,i<j ∧ pat'+id+' i j=c := by decide +kernel',
   '  have positive (i : Fin 5) : x i≠0 := colour_ne_zero p pi pat'+id+' x edge hits i',
   '  have diff (i j : Fin 5) (h : i≠j) : x i-x j≠0 := sub_ne_zero.mpr (xi.ne h)',
   '  apply excludes_pattern p pat'+id+' x edge ['+terms.join(',')+'] (lhs := '+left+')');
  let nz='(by norm_num : ('+q.scale+' : ℝ) ≠ 0)';for(const [f,p]of q.product){let z=f.length===1?'(positive '+f[0]+')':'(diff '+f[0]+' '+f[1]+' (by decide))';if(p!==1)z='(pow_ne_zero '+p+' '+z+')';nz='(mul_ne_zero '+nz+' '+z+')'}
  lines.push('  · exact '+nz,'  · change '+left+' = '+expanded.reduceRight((a,v)=>'('+v+' + '+a+')','0'),'    ring','','#print axioms Erdos132.TenEightTerminal.impossible'+id,'');
 }
 for(const id of [...new Set(negative.map(x=>x.witness.caseId))].sort())make(id,data[id]);
 lines.push('private def embed {m n : Nat} (a : Colouring m 5) (b : Colouring n 5)','    (v : Fin m → Fin n) (h : Fin 5 → Fin 5) (vi : ∀i j,v i=v j → i=j) (hi : ∀i j,h i=h j → i=j)','    (agree : ∀i j,i≠j → label b (v i) (v j)=h (label a i j)) : Embedding a b :=','  ⟨⟨v,fun {_ _} eq => vi _ _ eq⟩,⟨h,fun {_ _} eq => hi _ _ eq⟩,agree⟩','');
 for(let i=0;i<negative.length;i++){
  const r=negative[i],w=r.witness;lines.push('def word'+i+' : Colouring 10 5 := '+matrix([...r.w].map(Number),10),
   'theorem word'+i+'_impossible : ¬Realizable word'+i+' :=','  forbidden_subpattern (embed pat'+w.caseId+' word'+i+' '+V(w.sites)+' '+V(w.hues)+' (by decide +kernel) (by decide +kernel) (by decide +kernel)) impossible'+w.caseId,
   '#print axioms Erdos132.TenEightTerminal.word'+i+'_impossible','');
 }
 lines.push('end Erdos132.TenEightTerminal','');return lines.join('\n');
}
function runTen(raw,signed) {
 const t0=Date.now(),spokes=tenEightSpokes(raw),plans=tenEightQuantities(spokes),initial=tenEightPairs(raw,plans),faces=inducedCensus(raw,initial),terminal=witnessFive(signed,faces);
 if(terminal.length!==21||terminal.some(r=>!r.witness))throw Error('Unproved terminal among the eight-site rooted candidates');
 const byRoot=initial.map((g,i)=>({id:g.id,unary:spokes[i].spokes.length,complete_words:g.checked,circles:g.circles,six:g.missing_six,missing_other:faces[i].missing,remaining:faces[i].left.length}));
 return {source:makeTenTerminal(signed,terminal),summary:{candidate_rooted_forms:byRoot,finished_words:terminal,signed_identities:checkIdentities(signed),time_ms:Date.now()-t0}};
}

const dir=dirname(fileURLToPath(import.meta.url));
function read(path,hash){const result=readFileSync(path);if(createHash("sha256").update(result).digest("hex")!==hash)throw Error("Input digest mismatch at "+path);return result.toString("utf8")}
const raw=read(process.argv[2]??resolve(dir,"../../../models.tsv"),"896a69a6ea5656afd626777fe93ea8d0ee627d71abfeddba020c6e11465fce4e");
const signed=JSON.parse(read(resolve(dir,"four-five-site-certificates.json"),"62548440a8ca19d5a12bfb4a03246520d45b0b44d21d7b167754e3ea6a0f5c51"));
const out=runTen(raw,signed);
if(process.argv[3])writeFileSync(process.argv[3],out.source);else if(out.source!==readFileSync(resolve(dir,"TenEightTerminal.lean"),"utf8"))throw Error("Generated Lean source differs from checkout");
console.log(JSON.stringify(out.summary,null,2));
