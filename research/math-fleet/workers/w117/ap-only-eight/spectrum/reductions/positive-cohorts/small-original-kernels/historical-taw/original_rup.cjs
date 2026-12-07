'use strict';
const fs=require('node:fs'), path=require('node:path'), crypto=require('node:crypto'), assert=require('node:assert/strict');
const formula=function formula(){let d=[];for(const [m,s]of [[2,-1],[16,1]])for(let r=1;r<=Math.floor(277/m);r++)for(let a=1;a<279-m*r;a++)d.push(Array.from({length:m+1},(_,t)=>s*(a+t*r)));for(let j=1;j<140;j++)d.push([-(279-2*j),-(279-j)]);d.push([-278],[-277],Array.from({length:15},(_,i)=>262+i));return d;};
const unitClosure=function up(db){const occ=Array.from({length:557},()=>[]),units=[],base=new Uint8Array(db.length);for(let h=0;h<db.length;h++){base[h]=db[h].length;for(const x of db[h])occ[278+x].push(h);if(db[h].length===1)units.push(h)}return g=>{const a=new Int8Array(279),reason=new Int32Array(279),counts=base.slice(),trail=[];function enq(x,h){let i=Math.abs(x),v=Math.sign(x);if(a[i])return a[i]===v;a[i]=v;reason[i]=h+1;trail.push(x);return true}let fail=-1;for(const x of g)if(!enq(x,-1))throw Error('contradictory input');for(const h of units)if(!enq(db[h][0],h)){fail=h;break}for(let t=0;t<trail.length&&fail<0;t++)for(const h of occ[278-trail[t]]){if(--counts[h]>1)continue;let candidate=null,sat=false;for(const y of db[h]){const k=a[Math.abs(y)]*Math.sign(y);if(k>0){sat=true;break}if(k===0)candidate=y}if(sat)continue;if(candidate===null){fail=h;break}enq(candidate,h)}if(fail<0)return{facts:trail};const need=new Uint8Array(279),hs=[],gs=new Set();for(const x of db[fail]){if(a[Math.abs(x)]*Math.sign(x)!==-1)throw Error('wrong conflict');need[Math.abs(x)]=1}for(let i=trail.length-1;i>=0;i--){const x=trail[i];if(!need[Math.abs(x)])continue;const h=reason[Math.abs(x)]-1;if(h<0){gs.add(x);continue}hs.push(h+1);for(const y of db[h])if(y!==x)need[Math.abs(y)]=1}return{hints:hs.reverse().concat(fail+1),row:g.filter(x=>gs.has(x)).map(x=>-x)}}};
const positive=function positive(db,context,hints){const A=new Set(context);for(let i=0;i<hints.length;i++){const r=db[hints[i]-1];if(!r||r.some(x=>A.has(x)))throw Error('satisfied hint '+hints[i]);const rest=r.filter(x=>!A.has(-x));if(!rest.length&&i===hints.length-1)return true;if(rest.length!==1)throw Error('nonunit');A.add(rest[0]);}throw Error('no terminal');};

const [mode,guardFile,folder]=process.argv.slice(2);
const input=JSON.parse(fs.readFileSync(guardFile,'utf8')), g=input.guard, id=input.id;
const D=formula(), n=D.length, original="p cnf 278 21602\n"+D.map(c=>c.join(" ")+" 0\n").join("");
const sha=v=>crypto.createHash('sha256').update(v).digest('hex');
assert.equal(sha(original),"0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729");
assert.equal(new Set(g.map(Math.abs)).size,g.length);
fs.mkdirSync(folder,{recursive:true});
const file=name=>path.join(folder,name);
const close=unitClosure(D);
const root=close(g);
if(mode==="prepare"){
 if(root.hints){fs.writeFileSync(file("tree.i16le"),Buffer.alloc(2));console.log("DIRECT_SOURCE_CONFLICT");process.exit(0);}
 const a=new Set(root.facts), reduced=D.filter(r=>!r.some(x=>a.has(x))).map(r=>r.filter(x=>!a.has(-x)));
 assert(reduced.every(r=>r.length>=2));
 fs.writeFileSync(file("reduced.cnf"),"p cnf 278 "+reduced.length+"\n"+reduced.map(c=>c.join(" ")+" 0\n").join(""));
 fs.writeFileSync(file("preprocess.json"),JSON.stringify({id,guard:g,original_sha256:sha(original),facts:root.facts,reduced_clauses:reduced.length,reduced_sha256:sha(fs.readFileSync(file('reduced.cnf')))},null,2)+"\n");
 process.exit(0);
}
assert.equal(mode,"check");
const data=fs.readFileSync(file("tree.i16le"));assert.equal(data.length%2,0);
let position=0,splits=0,leaves=0,maxDepth=0,hints=0,added=0;
const db=D.slice(), layer=n+g.length;
const one=fs.openSync(file("original-only-additions.lrat"),"w"),two=fs.openSync(file("original-plus-guard.lrat"),"w");
const canonical=new Map();
function add(row,hs){
 positive(db,row.map(x=>-x),hs);
 const key=row.slice().sort((a,b)=>a-b).join(",");
 if(canonical.has(key))return canonical.get(key);
 hints+=hs.length;added++;
 const i=db.length+1, shifted=h=>h<=n?h:h+g.length;
 fs.writeSync(one,i+" "+row.join(" ")+" 0 "+hs.join(" ")+" 0\n");
 fs.writeSync(two,(i+g.length)+" "+row.join(" ")+" 0 "+hs.map(shifted).join(" ")+" 0\n");
 db.push(row);canonical.set(key,i);
 return i;
}
function visit(ctx,depth){
 if(position>=data.length)throw Error("incomplete genuine signed tree at word "+position/2);
 const v=data.readInt16LE(position);position+=2;maxDepth=Math.max(maxDepth,depth);
 if(!v){leaves++;const q=close(ctx);if(!q.hints)throw Error("claimed terminal is not an original RUP conflict at word "+position/2);return add(q.row,q.hints);}
 assert(Math.abs(v)<=278&&!ctx.includes(v)&&!ctx.includes(-v));
 splits++;
 const l=visit(ctx.concat(v),depth+1),r=visit(ctx.concat(-v),depth+1),a=db[l-1],b=db[r-1];
 if(!a.includes(-v))return l;
 if(!b.includes(v))return r;
 const row=[...new Set(a.filter(x=>x!==-v).concat(b.filter(x=>x!==v)))];
 return add(row,[l,r]);
}
const last=visit(g,0);assert.equal(position,data.length);assert.equal(splits+1,leaves);
assert(db[last-1].every(x=>g.includes(-x)));
let terminal=last, target=g.map(x=>-x);
if(db[last-1].join(",")!==target.join(","))terminal=add(target,[last]);
assert(terminal>n);
const cols=g.map((x,i)=>n+i+1),finalHints=cols.concat(terminal+g.length);
const dd=D.concat(g.map(x=>[x]),db.slice(n));positive(dd,[],finalHints);
fs.writeSync(two,(dd.length+1)+" 0 "+finalHints.join(" ")+" 0\n");
fs.closeSync(one);fs.closeSync(two);
fs.writeFileSync(file('check.cnf'),"p cnf 278 "+layer+"\n"+D.concat(g.map(x=>[x])).map(c=>c.join(" ")+" 0\n").join(""));
const rec={id,guard:g,original_sha256:sha(original),tree_sha256:sha(data),words:data.length/2,branch_nodes:splits,original_unit_conflicts:leaves,maxdepth:maxDepth,positive_additions:added,positive_hints:hints,terminal_clause:db[terminal-1],unrestricted_final_row:terminal,signed_target:target,positive_lrat:sha(fs.readFileSync(file("original-only-additions.lrat"))),guarded_lrat:sha(fs.readFileSync(file("original-plus-guard.lrat"))),native:true,ordinary_lean:false,whole_H4_proved:false};
console.log(JSON.stringify(rec));fs.writeFileSync(file("source-replay.json"),JSON.stringify(rec,null,2)+"\n");
