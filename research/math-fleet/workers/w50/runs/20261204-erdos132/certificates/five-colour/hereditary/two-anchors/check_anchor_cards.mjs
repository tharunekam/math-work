function checkAnchorCards(n,models,types){
 const old=models[n-1],next=models[n],K=5;const ids=n=>Array.from({length:n},(_,i)=>i);
 const ix=(n,i,j)=>{const a=Math.min(i,j),b=Math.max(i,j);return a*(2*n-a-1)/2+b-a-1;};
 const tables=(k,b)=>b.map(([id,w])=>({id,w,k,vs:ids(k),e:(i,j)=>w[ix(k,i,j)]}));
 const prev=tables(n-1,old),tar=tables(n,next),inverse=new Map;
 const key=x=>x.join(''),all=[0,1,2,3,4],count={};
 function normalize(vals){const by=[],newFor=new Map;const t=vals.map(v=>{if(!newFor.has(v)){newFor.set(v,by.length);by.push(v);}return newFor.get(v);});
  for(const h of all)if(!newFor.has(h)){newFor.set(h,by.length);by.push(h);}
  return {canon:key(t),by,at:all.map(v=>newFor.get(v)),used:new Set(vals).size};}
 function four(G,anchors){const w=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)w.push(G.e(anchors[i],anchors[j]));return normalize(w);}
 function perms(v){return v.length?v.flatMap(x=>perms(v.filter(z=>z!==x)).map(p=>[x,...p])):[[]];}
 function tuples(v){const out=[];for(const a of v)for(const b of v)if(b!==a)for(const c of v)if(c!==a&&c!==b)for(const d of v)if(d!==a&&d!==b&&d!==c)out.push([a,b,c,d]);return out;}
 const perm4=perms(ids(4)),lookups={};
 function build(bank,k){const map=new Map,allQ=tuples(ids(k));for(const g of bank)for(const A of allQ){const d=four(g,A);if(d.used<4)continue;
  const group=map.get(d.canon)||[];const rest=g.vs.filter(x=>!A.includes(x)),sigs=rest.map(x=>A.map(t=>d.at[g.e(x,t)]).join(''));
  group.push({g,A,rest,sigs,norm:d});map.set(d.canon,group);}
  return map;}
 const oldIdx=build(prev,n-1),newIdx=build(tar,n),negIdx=new Map;
 function packCard(chart){
   const ss=chart.rest.map((v,i)=>[chart.sigs[i],v]).sort((a,b)=>(a[0]<b[0]?-1:a[0]>b[0]?1:0));
   if(new Set(ss.map(v=>v[0])).size!==ss.length)throw Error("anchor does not distinguish exterior sites");
   const sig=ss.map(v=>v[0]),word=[];for(let i=0;i<ss.length;i++)for(let j=i+1;j<ss.length;j++)word.push(chart.norm.at[chart.g.e(ss[i][1],ss[j][1])]);
   return {sig,w:word.join(""),id:chart.g.id,sites:[...chart.A,...ss.map(v=>v[1])],hues:chart.norm.by};
 }
 function ck(a){return a.sig.join(".")+"/"+a.w;}
 function drop(c,i){
  const keep=ids(c.sig.length).filter(j=>j!==i),ss=keep.map(j=>c.sig[j]),ww=[];
  for(const a of keep)for(const b of keep)if(a<b)ww.push(c.w[ix(c.sig.length,a,b)]);
  return {sig:ss,w:ww.join("")};
 }
 function glue(a,b,base,h){
  const sig=[...new Set(a.sig.concat(b.sig))].sort();if(sig.length!==base.sig.length+2)return null;
  const word=[];for(let i=0;i<sig.length;i++)for(let j=i+1;j<sig.length;j++){
   let x=a.sig.indexOf(sig[i]),y=a.sig.indexOf(sig[j]);if(x>=0&&y>=0){word.push(a.w[ix(a.sig.length,x,y)]);continue;}
   x=b.sig.indexOf(sig[i]);y=b.sig.indexOf(sig[j]);if(x>=0&&y>=0){word.push(b.w[ix(b.sig.length,x,y)]);continue;}word.push(h);}
  return {sig,w:word.join("")};
 }
 const seenRoots=new Set,results={};
 for(const type of types){
  const src=oldIdx.get(type)||[],tgt=newIdx.get(type)||[],oldCards=new Map,newCards=new Map;
  for(const r of src){const card=packCard(r);oldCards.set(ck(card),card);seenRoots.add(r.g.id);}
  for(const r of tgt){const card=packCard(r);newCards.set(ck(card),card);}
  const faces=new Map;
  for(const c of oldCards.values())for(let i=c.sig.length-1;i<c.sig.length;i++){
   const base=drop(c,i),key=ck(base);const entry=faces.get(key)||{base,parents:[]};entry.parents.push(c);faces.set(key,entry);}
  const todo=new Map;let pairChecks=0;
  for(const {base,parents} of faces.values())for(let x=0;x<parents.length;x++)for(let y=x+1;y<parents.length;y++){
   const a=parents[x],b=parents[y];for(let h=0;h<5;h++){const c=glue(a,b,base,h);if(c){pairChecks++;todo.set(ck(c),c);}}
  }
  const answer=[],bad=[];
  for(const [key,c] of todo){let i=0;for(;i<c.sig.length;i++)if(!oldCards.has(ck(drop(c,i))))break;
    if(i===c.sig.length){const target=newCards.get(key);if(target)answer.push(key);else bad.push(key);}}
  const missing=[...newCards.keys()].filter(s=>!answer.includes(s));
  results[type]={occurrences:src.length,parents:[...new Set(src.map(z=>z.g.id))],old_count:oldCards.size,faces:faces.size,
   edge_candidates_with_multiplicity:pairChecks,distinct_candidates:todo.size,survivors:answer.length,unmatched:bad,missing_targets:missing,
   old_cards:[...oldCards.entries()].sort((a,b)=>a[0].localeCompare(b[0])),target_cards:[...newCards.entries()].sort((a,b)=>a[0].localeCompare(b[0]))};
 }
 return {n,type_set:types,all_parents:seenRoots.size,levels:results};
}
import {readFileSync,writeFileSync} from "node:fs";
const here=new URL('.',import.meta.url);
const models=JSON.parse(readFileSync(new URL('nine-and-ten-models.json',here)));
const reply=checkAnchorCards(10,models,['012323','012324']);
if(reply.all_parents!==57)throw Error('a nine-site parent lacks both anchors');
for(const x of Object.values(reply.levels))if(x.unmatched.length||x.missing_targets.length)throw Error('incomplete classification');
const output=JSON.stringify(reply)+'\n';
if(process.argv[2])writeFileSync(process.argv[2],output);
for(const [shape,x] of Object.entries(reply.levels))console.log(JSON.stringify({shape,occurrences:x.occurrences,old:x.old_count,commonPrefixes:x.faces,choices:x.distinct_candidates,ten:x.survivors}));
