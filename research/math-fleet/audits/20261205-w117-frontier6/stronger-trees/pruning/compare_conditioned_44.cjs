#!/usr/bin/env node
// Pass original DIMACS, candidate 44-row DIMACS, then the exact F6Strength16 and F6Strength15 Lean sources.
'use strict';
function parseSource(s){
 const proof=new Map([...s.matchAll(/^theorem closed_([a-z]+) : Excluded (.*) :=\n  ([^\n]+)/gm)].map(m=>[m[1],m[3]]));
 const cuts=new Map([...s.matchAll(/^private def tape_closed_([yn]+) : Tree := (.*)$/gm)].map(m=>[m[1],m[2]]));
 const g=[...s.match(/^def guard : List Lit := (.*)$/m)[1].matchAll(/\((\d+),\s*(true|false)\)/g)].map(m=>(+m[1]+1)*(m[2]==='true'?1:-1));
 const visited=new Set();let tape='';
 function rec(path){const key=path||'root';if(visited.has(key))throw Error('cycle');visited.add(key);const p=proof.get(key);
 if(cuts.has(key)){if(p!=='exclude_tree _ tape_closed_'+key+' (by decide +kernel)')throw Error('cut ext');
 const tok=cuts.get(key).match(/\.split|\.leaf|\(|\)|\d+/g);let i=0;
 function enter(){if(tok[i++]!=='(')throw Error('open');let h=tok[i++],v;
 if(h==='.split'){const pivot=Number(tok[i++])+1;v=[pivot,enter(),enter()];tape+=String.fromCharCode(pivot&255,pivot>>>8)}
 else{if(h!=='.leaf')throw Error('leaf');i+=2;v=0;tape+='\x00\x00'}if(tok[i++]!==')')throw Error('close');return v}
 const t=enter();if(i!==tok.length)throw Error('unused');return t}
 const m=/^fork _ (\d+) closed_([yn]+) closed_([yn]+)$/.exec(p);if(!m||m[2]!==path+'y'||m[3]!==path+'n')throw Error('join: '+p);const v=(+m[1])+1,t=[v,rec(m[2]),rec(m[3])];tape+=String.fromCharCode(v&255,v>>>8);return t
 }
 const t=rec('');if(visited.size!==proof.size)throw Error('ignored');return {guard:g,tree:t,tape}
}
function project(original,additional,guard,tree) {
 const rows=[...original,...additional],OFFSET=278,ws=Array.from({length:557},()=>[]),idx=[],vals=new Int8Array(279),trail=[];let head=0;
 function value(l){return (l<0?-1:1)*vals[Math.abs(l)]}
 function put(l){const q=value(l);if(q)return q>0;trail.push(l);vals[Math.abs(l)]=l<0?-1:1;return true}
 function reset(m){while(trail.length>m)vals[Math.abs(trail.pop())]=0;head=m}
 for(let i=0;i<rows.length;i++){const r=rows[i];idx.push([0,1]);if(r.length===1){if(!put(r[0]))throw Error('base clash')}else{ws[OFFSET+r[0]].push(i);ws[OFFSET+r[1]].push(i)}}
 function bcp(){while(head<trail.length){const l=-trail[head++],watchers=ws[l+OFFSET];let j=0;
 while(j<watchers.length){const id=watchers[j],c=rows[id],w=idx[id],wi=c[w[0]]===l?0:1;
 if(c[w[wi]]!==l)throw Error('broken watch');const other=w[wi^1],o=c[other];if(value(o)>0){j++;continue}
 let move=-1;for(let t=0;t<c.length;t++){if(t!==other&&value(c[t])>=0){move=t;break}}
 if(move>=0){w[wi]=move;watchers[j]=watchers[watchers.length-1];watchers.pop();ws[OFFSET+c[move]].push(id)}
 else{if(!put(o))return id+1;j++}}}return 0}
 let dropped=0,keptSplits=0,oldLeaves=0,newLeaves=0,early=0,decided=0,cutConflicts=0,sourceConflicts=0,memo=new Map(),rootBP=[];let tape='';
 function count(t){if(!t)return 1;if(memo.has(t))return memo.get(t);const v=count(t[1])+count(t[2]);memo.set(t,v);return v}
 function stop(t){const m=count(t);dropped+=m-1;newLeaves++;if(t)early++;tape+='\x00\x00'}
 function rec(t,d){const res=bcp();if(res){if(res>original.length)cutConflicts++;else sourceConflicts++;stop(t);return}if(d===0)rootBP=trail.slice();
 if(!t)throw Error('original leaf now survives');const [v,pos,neg]=t;const mark=trail.length;
 if(put(v))rec(pos,d+1);else{decided++;stop(pos)}reset(mark);
 if(put(-v))rec(neg,d+1);else{decided++;stop(neg)}reset(mark);
 keptSplits++;tape+=String.fromCharCode(v&255,v>>>8)}
 for(const lit of guard)if(!put(lit))throw Error('guard');oldLeaves=count(tree);rec(tree,0);if(oldLeaves!==newLeaves+dropped||newLeaves!==keptSplits+1)throw Error('count');
 return {originalLeaves:oldLeaves,retainedLeaves:newLeaves,savedLeaves:dropped,retainedSplits:keptSplits,early,decided,cutConflicts,sourceConflicts,rootUnits:rootBP.length,rootAdded:rootBP.filter(l=>!guard.includes(l)),tape}
}
const fs=require('node:fs'),crypto=require('node:crypto');
const read=p=>fs.readFileSync(p,'ascii');
const sha=s=>crypto.createHash('sha256').update(s,'latin1').digest('hex');
const cnf=s=>s.trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1));
const [original,extra,...src]=process.argv.slice(2);
if(src.length!==2 || sha(read(original))!=='0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729'||sha(read(extra))!=='771168008527c12893c7b71b8481bfe7f1e48400afadda3b99dbb5d2a2377d4e')throw Error('input identity');
const rows=cnf(read(original)),additional=cnf(read(extra));
for (const [index,path] of src.entries()) { const s=read(path),{tree,guard,tape}=parseSource(s);
 const known=[["24b6d71241c5bf6adf4bbad153a42ada9bd44fde93c8907c8971d9b35bac0a06","14089423abfeeb89bc69d77b9612e9c03b282c74bc1e63895f9edf787d57f7d1"],["903bb6f97cfd6746ca8f2471a1a659a04681f496fe54e9fb52ab1e38e784b8bf","3b8efee0193aed2144a5e1340475da8f886dd5e118adf28dca71ca9b61d6403b"]][index];
 if(sha(s)!==known[0]||sha(tape)!==known[1])throw Error('source topology');
 for(const [name,extras] of [['original',[]],['conditional-44',additional]]) {const z=project(rows,extras,guard,tree);z.projected_raw_sha256=sha(z.tape);delete z.tape;
 console.log(JSON.stringify({source_sha256:sha(s),source_tape_sha256:sha(tape),formula:name,guard,...z})); }
}
