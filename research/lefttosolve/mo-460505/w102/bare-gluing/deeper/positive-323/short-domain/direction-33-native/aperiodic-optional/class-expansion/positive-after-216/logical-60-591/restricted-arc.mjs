import {readFileSync,writeFileSync} from 'node:fs';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {createHash} from 'node:crypto';
import path from 'node:path';
const setup=(data)=>{
const N=2187,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(b,m)=>{if(!b)throw Error(m);};
const small=Array.from({length:81},(_,x)=>Array.from({length:81},(_,y)=>{let t=0,u=x,v=y,p=1;while(u||v){t+=p*((u%3+v%3)%3);u=Math.floor(u/3);v=Math.floor(v/3);p*=3;}return t;}));
const add=(x,y)=>small[x%81][y%81]+81*small[Math.floor(x/81)][Math.floor(y/81)],neg=Array.from({length:N},(_,x)=>add(x,x)),rep=neg.map((n,i)=>Math.min(i,n)),sub=(x,y)=>add(x,neg[y]),arm=(d,t)=>[d,rep[add(d,t)],rep[sub(d,t)]],canon=(d,t)=>Math.min(...arm(d,t))*N+t,canonical=c=>canon(Math.floor(c/N),c%N);
const {spec,second,original,records,derived,edges}=data;const horn=new Map(edges.map(([x,ys])=>[canonical(x),ys.map(canonical)])),cached=new Map();
const closeOne=c=>{if(cached.has(c))return cached.get(c);const a=new Set([c]),Q=[c];for(let j=0;j<Q.length;j++)for(const y of horn.get(Q[j])??[])if(!a.has(y)){a.add(y);Q.push(y);}cached.set(c,Q);return Q;};
const clauses=[...records.map((r,i)=>[r.extra_signed_families.map(([d,t])=>canon(d,t)),'physical',i]),...derived.map((r,i)=>[r.literals.map(canonical),'carriers',i])];
const clauseMap=new Map();for(let i=0;i<clauses.length;i++)for(const c of clauses[i][0]){if(!clauseMap.has(c))clauseMap.set(c,[]);clauseMap.get(c).push(i);}
const bareCells=[[1,0]],cat=spec.catalogue;for(const [i,j,k]of cat.specification){const p=[[i,0],[j,0],[k,1]].map(([i,a])=>3*cat.rows[i].reduce((n,x)=>3*n+x,0)+(cat.phases[i]+a)%3),t=add(p[0],add(p[1],p[2]));for(const [i,j]of [[0,1],[0,2],[1,2]])bareCells.push([rep[sub(p[i],p[j])],t]);}
const make=(cells)=>{const pos=new Set();for(const [d,t]of cells)for(const x of closeOne(canon(d,t)))pos.add(x);const values=new Map(),short=[];for(const c of pos){const t=c%N;for(const d of arm(Math.floor(c/N),t)){if(values.has(d)&&values.get(d)!==t)return{bad:['different_signed_values',d,values.get(d),t]};values.set(d,t);}}
for(const [d,t]of values)if(!t)short.push(d);const forbidden=new Set();for(let i=1;i<short.length;i++)for(let j=0;j<i;j++){forbidden.add(rep[add(short[i],short[j])]);forbidden.add(rep[sub(short[i],short[j])]);}for(const d of short)if(forbidden.has(d))return{bad:['collinear_shorts',d]};const cs=new Set();for(const c of pos)for(const i of clauseMap.get(c)??[])cs.add(i);for(const i of cs)if(clauses[i][0].every(c=>pos.has(c)))return{bad:['clause',...clauses[i].slice(1)]};return{pos,values,short,forbidden,cs};};
const bank=new Map;const geometry=(cells)=>({cells,values:new Map(cells),shorts:cells.filter(p=>p[1]===0).map(p=>p[0]),form:cells.map(p=>p.join(',')).sort().join(';')});
const empty=Array.from({length:36},()=>new Set());data.rebuild(cat,original,empty,r=>{const allowed=data.allow[r.support];if(!allowed.has(r.id))return;const x=geometry(r.cells);x.logic=make(r.cells);bank.set(r.support+':'+r.id,x);});
const pair=(a,b)=>{if(a.form===b.form)return true;let meet=0;for(const [x,v]of a.cells){if(!b.values.has(x))continue;if(++meet>1||v!==0||b.values.get(x)!==0)return false;}return true;};
function conflicts(a,b){if(a.bad)return a.bad;if(b.bad)return b.bad;for(const [d,t]of b.values)if(a.values.has(d)&&a.values.get(d)!==t)return ['inconsistent',d];for(const d of b.short)if(a.forbidden.has(d))return ['short_cap',d];for(const d of a.short)if(b.forbidden.has(d))return ['short_cap',d];for(const i of b.cs){const [list,stage,id]=clauses[i];if(list.every(c=>a.pos.has(c)||b.pos.has(c)))return ['clause',stage,id];}return null;}
const first=geometry(spec.primary_tables[1]);
function node(index,domains,path){const sec=second[index],fixed=[first,geometry(sec.cells),...path.map(k=>bank.get(k.join(':')))];check(fixed.every(Boolean),'absent fixed model');const whole=make([...bareCells,...fixed.flatMap(geo=>geo.cells)]);
 if(whole.bad)return {status:'excluded_fixed',bad:whole.bad};
 for(let i=1;i<fixed.length;i++)for(let j=0;j<i;j++)if(!pair(fixed[i],fixed[j]))return{status:'excluded_fixed_geometry',pair:[i,j]};
 const fixedKeys=new Set([7,19,...path.map(q=>q[0])]),remaining=Array.from({length:36},()=>[]),evidence=Array.from({length:36},()=>[]);
 for(let s=0;s<36;s++)for(const n of domains[s]){
   const cand=bank.get(s+':'+n);check(!!cand,'missing native row '+s+':'+n);const fail=conflicts(whole,cand.logic),i=fail?-1:fixed.findIndex(q=>!pair(cand,q));if(fail||i!==-1)evidence[s].push([n,fail??['fixed_geometry',i]]);else remaining[s].push(n);
 }
 const e=remaining.findIndex(x=>!x.length);if(e>=0)return{status:'excluded_empty',support:e,reasons:evidence[e]};
 const rounds=[];
 for(let round=0;round<6;round++){
   const small=remaining.map((v,s)=>[v.length,s]).filter(([n,s])=>!fixedKeys.has(s)&&n>0&&n<=12).sort((a,b)=>a[0]-b[0]||a[1]-b[1]).slice(0,5);
   if(!small.length)break;
   const caches=small.map(([,s])=>[s,remaining[s].map(id=>{const r=bank.get(s+':'+id);return {r,j:make([...bareCells,...fixed.flatMap(x=>x.cells),...r.cells])};})]);
   const drops=[];const next=remaining.map((ids,s)=>ids.filter(id=>{
      const a=bank.get(s+':'+id);for(const [j,records] of caches){if(j===s)continue;
       if(!records.some(({r,j})=>pair(a,r)&&!conflicts(j,a.logic))){drops.push([s,id,j]);return false;}}
      return true;}));
   if(!drops.length)break;rounds.push(drops);for(let s=0;s<36;s++)remaining[s]=next[s];
   const empty=remaining.findIndex(ids=>!ids.length);
   if(empty>=0)return {status:'excluded_restricted_arc',support:empty,rounds};
 }
 const ord=remaining.map((a,s)=>[a.length,s]).filter(([,s])=>!fixedKeys.has(s)).sort((a,b)=>a[0]-b[0]||a[1]-b[1]);if(!ord.length)return{status:'all_native_assigned'};
 const s=ord[0][1];return{status:'bounded',mandatory:s,ids:remaining[s],remaining};
}
return{node};
};
const read=p=>JSON.parse(readFileSync(p));
const hash=s=>createHash('sha256').update(s).digest('hex');
if(typeof Uint8Array.fromBase64!=='function')Uint8Array.fromBase64=s=>Uint8Array.from(Buffer.from(s,'base64'));
if(process.argv[1] && import.meta.url===pathToFileURL(process.argv[1]).href){
 const [location,originalText,prefixText,budgetText,out]=process.argv.slice(2);
 const study=path.resolve(location),sample=path.resolve(study,'../../../..'),original=Number(originalText),budget=Number(budgetText),prefix=JSON.parse(prefixText);
 if(![35,42,59,60,136,151,152,154].includes(original)||!Number.isSafeInteger(budget)||budget<=0||budget>10000||prefix.length!==1)throw Error('Supply owned original, one first native prefix, positive node budget (up to 10000), and output path');
 const spec=read(path.resolve(study,'../../fixed-host-quotient.json')),second=read(path.resolve(study,'../../primary-1664-native-35.json')).cases;
 const native=path.join(sample,'template-bank/joint-independent/global-cap'),mining=path.join(sample,'nonvector-plane-1/bare-after-39/ambient-mining');
 const domain=read(path.join(study,'after-153','1664-'+String(original).padStart(3,'0'),'root.json')).receipt.remaining_all_options;
 const signed=read(path.join(study,'forest-derived-bare-clauses/combined-471.json'));
 const implications=read(path.join(mining,'signed-gluing/complete-census-636579.json')).edges;
 const pairs=read(path.join(native,'unique-native-gluing/forest-native/native-471-signed-binaries.json'));
 const {rebuildNativeRows}=await import(pathToFileURL(path.join(native,'native-quotient-enumeration.mjs')));
 const ops=setup({spec,second,original:read(path.join(native,'native-36-original-survivor-bitmaps.json')).supports,records:signed.records,derived:pairs.derived_binary_exclusions,edges:implications,allow:domain.map(x=>new Set(x)),rebuild:rebuildNativeRows});
 const history={specimen:323,condition:[1297,33],primary:1664,original,prefix,source_clauses:'0b135a1aeec58a44bc49cd5076bbc737da2af5c2',carrier_pairs:'ec2bfb7f9ae912ac62a30ea1e855aaea43c25c24',visited:[],pending:[prefix],best:[],accepted:null};
 let replayArgs=process.argv[7];if(replayArgs){const ck=read(replayArgs);if(ck.original!==original||JSON.stringify(ck.prefix)!==JSON.stringify(prefix))throw Error('checkpoint identity');Object.assign(history,ck);}
 for(let count=0;history.pending.length&&!history.accepted&&count<budget;count++){
  const p=history.pending.pop(),r=ops.node(original,domain,p),c={path:p,status:r.status};
  if(r.status==='bounded'){c.support=r.mandatory;c.ids=r.ids;if(p.length>history.best.length)history.best=p;
   for(let i=r.ids.length-1;i>=0;i--)history.pending.push([...p,[r.mandatory,r.ids[i]]]);}
  else if(r.status==='all_native_assigned')history.accepted=p;
  else{Object.assign(c,r);if(c.reasons){c.reasons_sha256=hash(JSON.stringify(c.reasons));c.examined=c.reasons.length;delete c.reasons;}}
  history.visited.push(c);
 }
 writeFileSync(out,JSON.stringify(history)+'\n');
 console.log(JSON.stringify({visited:history.visited.length,pending:history.pending.length,best:history.best.length,accepted:!!history.accepted}));
}
