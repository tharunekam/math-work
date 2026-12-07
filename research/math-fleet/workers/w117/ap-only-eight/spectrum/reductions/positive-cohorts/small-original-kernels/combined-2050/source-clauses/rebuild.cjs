"use strict";
function formula(){const D=[];for(let d=1;d<=138;d++)for(let a=1;a+2*d<=278;a++)D.push([-a,-(a+d),-(a+2*d)]);for(let d=1;d<=17;d++)for(let a=1;a+16*d<=278;a++)D.push(Array.from({length:17},(_,j)=>a+j*d));for(let d=1;d<=139;d++)D.push([-(279-2*d),-(279-d)]);D.push([-278],[-277],Array.from({length:15},(_,j)=>262+j));return D}
function up(db){const occ=Array.from({length:557},()=>[]),units=[],base=new Uint8Array(db.length);for(let h=0;h<db.length;h++){base[h]=db[h].length;for(const x of db[h])occ[278+x].push(h);if(db[h].length===1)units.push(h)}return g=>{const a=new Int8Array(279),reason=new Int32Array(279),counts=base.slice(),trail=[];function enq(x,h){let i=Math.abs(x),v=Math.sign(x);if(a[i])return a[i]===v;a[i]=v;reason[i]=h+1;trail.push(x);return true}let fail=-1;for(const x of g)if(!enq(x,-1))throw Error('contradictory input');for(const h of units)if(!enq(db[h][0],h)){fail=h;break}for(let t=0;t<trail.length&&fail<0;t++)for(const h of occ[278-trail[t]]){if(--counts[h]>1)continue;let candidate=null,sat=false;for(const y of db[h]){const k=a[Math.abs(y)]*Math.sign(y);if(k>0){sat=true;break}if(k===0)candidate=y}if(sat)continue;if(candidate===null){fail=h;break}enq(candidate,h)}if(fail<0)return{facts:trail};const need=new Uint8Array(279),hs=[],gs=new Set();for(const x of db[fail]){if(a[Math.abs(x)]*Math.sign(x)!==-1)throw Error('wrong conflict');need[Math.abs(x)]=1}for(let i=trail.length-1;i>=0;i--){const x=trail[i];if(!need[Math.abs(x)])continue;const h=reason[Math.abs(x)]-1;if(h<0){gs.add(x);continue}hs.push(h+1);for(const y of db[h])if(y!==x)need[Math.abs(y)]=1}return{hints:hs.reverse().concat(fail+1),row:g.filter(x=>gs.has(x)).map(x=>-x)}}}
function pos(db,row,hints){const state=new Set(row.map(x=>-x));for(let i=0;i<hints.length;i++){const r=db[hints[i]-1];if(!r||r.some(x=>state.has(x)))throw Error('satisfied hint '+hints[i]);const left=r.filter(x=>!state.has(-x));if(left.length===1)state.add(left[0]);else if(!left.length&&i===hints.length-1)return;else throw Error('wrong hint '+hints[i])}throw Error('incomplete hints')}

function recompile(input) {
  const D=formula(),G=JSON.parse(input.G),L=new Set(JSON.parse(input.Y).ids);
  const parse=s=>s.trim().split(/\r?\n/).map(x=>x.trim().split(/\s+/).map(Number).filter(Boolean));
  const steps=s=>s.trim().split(/\r?\n/).map(x=>{let t=x.trim().split(/\s+/).map(Number),p=t.indexOf(0);return {id:t[0],clause:t.slice(1,p),hints:t.slice(p+1,-1)}});
  const S=parse(input.S),O=parse(input.O),ev=JSON.parse(input.ev);
  const old=O.map(c=>c.map(x=>-x)),isPrefix=(a,b)=>a.length<=b.length&&a.every((x,j)=>x===b[j]);
  let leaves=old.map(g=>({g,ids:G.map((s,j)=>isPrefix(g,s)?j:-1).filter(j=>j>=0)}));
  const uncovered=G.map((g,i)=>({g,ids:[i]})).filter(q=>!old.some(g=>isPrefix(g,q.g)));
  leaves=leaves.concat(uncovered);
  const news=uncovered.filter(q=>L.has(q.ids[0])),basis=S.concat(news.map(q=>q.g.map(x=>-x))),tree={kids:{}};
  for(let p of leaves){let t=tree;for(let l of p.g){t.kids[l]??={kids:{}};t=t.kids[l]}t.leaf=p}
  const db=D.concat(basis),proof=[];
  function add(database,tape,clause,hints){pos(database,clause,hints);database.push(clause);tape.push({id:database.length,clause,hints});return database.length}
  let qmap=h=>h>D.length+S.length?h+news.length:h;
  for(let q of steps(input.reverse)){let id=add(db,proof,q.clause,q.hints.map(qmap));if(id!==qmap(q.id))throw Error('reverse offset')}
  let U=up(db),cover=[];
  function walk(t,g) {
    if(t.leaf){let yes=t.leaf.ids.every(i=>L.has(i));if(yes&&!U(g).hints)throw Error('absent known target');return {yes,ids:t.leaf.ids,blocks:yes?[t.leaf]:[]}}
    let ids=[],parts=[],all=true;for(let [k,child] of Object.entries(t.kids)){let v=walk(child,g.concat(+k));ids.push(...v.ids);parts.push(...v.blocks);all&&=v.yes}
    ids.sort((a,b)=>a-b);
    if(!all)return {yes:false,ids,blocks:parts};
    let p=U(g);if(!p.hints)throw Error('unproved split');
    add(db,proof,g.map(x=>-x),p.hints);U=up(db);return {yes:true,ids,blocks:[{g,ids}]};
  }
  cover=walk(tree,[]).blocks;
  if(cover.flatMap(q=>q.ids).length!==L.size)throw Error('wrong cover');
  const preliminaryLength=proof.length;
  const shortened=[],U0=up(D);
  let trials=0;
  for(let z of cover) {
    let start=z.g.slice(),best=U(start).row.map(x=>-x);
    const less=(a,b)=>a.length<b.length||(a.length===b.length&&JSON.stringify(a)<JSON.stringify(b));
    let orders=[start,start.slice().reverse(),start.slice().sort((x,y)=>x-y),start.slice().sort((x,y)=>y-x),start.slice().sort((x,y)=>Math.abs(x)-Math.abs(y)),start.slice().sort((x,y)=>Math.abs(y)-Math.abs(x))];
    for(let order of orders){let g=start.slice();for(let a of order){if(!g.includes(a))continue;let w=g.filter(x=>x!==a);trials++;const p=U(w);if(p.hints)g=p.row.map(x=>-x)}if(less(g,best))best=g}
    let c=best.map(x=>-x),p=U(best),id=add(db,proof,c,p.hints);
    shortened.push({guard:best,id,first:z.ids[0],last:z.ids.at(-1),bare:!!U0(best).hints});
    U=up(db);
  }
  let keep=shortened.filter((s,i)=>!s.bare&&!shortened.some((v,j)=>j!==i&&v.guard.every(x=>s.guard.includes(x))&&(v.guard.length<s.guard.length||j<i)));
  const outbasis=keep.map(q=>q.guard.map(x=>-x));
  function slice(n,trace,ids) {
    let needed=new Set();
    function use(h){if(h<=n||needed.has(h))return;let q=trace[h-n-1];if(!q||q.id!==h)throw Error('proof index');needed.add(h);q.hints.forEach(use)}
    ids.forEach(use);const remap=new Map(),short=[];
    function name(h){if(h<=n)return h;if(!remap.has(h))throw Error('bad remap');return remap.get(h)}
    for(let q of trace)if(needed.has(q.id)){const hints=q.hints.map(name);remap.set(q.id,n+short.length+1);short.push({id:n+short.length+1,clause:q.clause,hints})}
    return {trace:short,targets:ids.map(name)};
  }
  const fwd=slice(D.length+basis.length,proof,keep.map(q=>q.id));
  const rb=D.concat(outbasis),reverse=[],U1=up(rb),oldMap=new Map(),oldTargets=[];
  for(let [i,c] of O.entries()){let p=U1(c.map(x=>-x));if(!p.hints)throw Error('missing old row '+i);oldMap.set(D.length+i+1,add(rb,reverse,c,p.hints))}
  for(let q of steps(input.forward)){let hs=q.hints.map(h=>h<=D.length?h:oldMap.get(h));if(hs.some(x=>!x))throw Error('forward reference');oldMap.set(q.id,add(rb,reverse,q.clause,hs))}
  for(let id of ev.forward.ids)oldTargets.push(oldMap.get(id));
  for(let p of news){let q=U1(p.g);if(!q.hints)throw Error('missing new '+p.ids[0]);oldTargets.push(add(rb,reverse,p.g.map(x=>-x),q.hints))}
  const rev=slice(D.length+outbasis.length,reverse,oldTargets);
  function verify(seed,r,target){let db=D.concat(seed);for(let s of r.trace){if(s.id!==db.length+1)throw Error('nonconsecutive');pos(db,s.clause,s.hints);db.push(s.clause)}for(let [j,i] of r.targets.entries()){let a=target[j],b=db[i-1];if(a.length!==b.length||a.some(l=>!b.includes(l)))throw Error('wrong target')}}
  verify(basis,fwd,outbasis);verify(outbasis,rev,basis);
  return {basis,outbasis,forward:fwd,reverse:rev,new_ids:news.map(q=>q.ids[0]),cover:cover.map(z=>({guard:z.g,first:z.ids[0],last:z.ids.at(-1),count:z.ids.length})),shortened,trials,preliminaryLength};
}
const fs = require("node:fs");
const names = ["G","Y","S","O","ev","forward","reverse"];
if(process.argv.length!==9)throw Error("Expected original-roster.json, ledger2050.json, old-short126.cnf, recovered141.cnf, old-equivalence.json, old-forward.lrat, old-reverse.lrat.");
const input=Object.fromEntries(names.map((k,i)=>[k,fs.readFileSync(process.argv[2+i],"utf8")]));
const result=recompile(input);
console.log(JSON.stringify({maximal:result.cover.length,strong:result.outbasis.length,literals:result.outbasis.flat().length,forward:result.forward.trace.length,reverse:result.reverse.trace.length}));
