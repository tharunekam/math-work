#!/usr/bin/env node
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const [directory,formulaFile,rosterFile]=process.argv.slice(2);
const sha=bytes=>crypto.createHash('sha256').update(bytes).digest('hex');
const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
function check(ok,message){if(!ok)throw Error(message)}
function independentOriginal(formula){const n=278,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}

const meta=JSON.parse(fs.readFileSync(path.join(directory,'complete.json')));
const formula=fs.readFileSync(formulaFile),canonical=fs.readFileSync(rosterFile);
check(sha(formula)===meta.source_sha256&&sha(canonical)===meta.roster_sha256,'source header');
const rows=formula.toString().trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).slice(0,-1).map(Number));
const root=JSON.parse(canonical)[1242];check(equal(root,meta.canonical_guard),'wrong canonical assignment');
const replay=independentOriginal(rows);
const makeGuard=function prefixGuard(base,p){const s=new Set(p),g=base.slice(),last=p.at(-1);for(let x=0;x<=last;x++){const physical=277-2*x;g.push(s.has(x)?physical:-physical)}return [...new Set(g)]};
const parts=[];let total=0;
for(const c of meta.chunks){
  const stored=fs.readFileSync(path.join(directory,c.name),'ascii').trimEnd(),raw=Buffer.from(stored,'base64');
  check(stored===raw.toString('base64')&&sha(raw)===c.sha256&&raw.length===c.length&&c.offset===total,'bad Git proof part');
  parts.push(raw);total+=raw.length;
}
const whole=Buffer.concat(parts);
check(sha(whole)===meta.joined_raw_sha256&&2*meta.original_words===whole.length,'broken full source tape');
const seenNodes=new Set(),seenTapes=new Set();
function rup(guard,hints){
  const known=new Set(guard);check(!guard.some(x=>known.has(-x)),'inconsistent prefix');
  for(let i=0;i<hints.length;i++){
    const row=rows[hints[i]-1];check(row&&!row.some(x=>known.has(x)),'non-RUP/satisfied hint');
    const undecided=row.filter(x=>!known.has(-x));
    if(!undecided.length){check(i+1===hints.length,'surplus RUP hint');return}
    check(undecided.length===1,'not an original unit');known.add(undecided[0]);
  }
  throw Error('source RUP proof did not produce contradiction');
}
function inspect(id,prefix){
  check(!seenNodes.has(id),'cycle or duplicated subtree');seenNodes.add(id);
  const node=meta.nodes[id-1];check(node.id===id&&equal(node.prefix,prefix),'wrong prefix');
  const cube=makeGuard(root,prefix);
  if(node.type==='source-rup'){rup(cube,node.hints);return}
  if(node.type==='source-original-ap'){
    const t=meta.cases[node.tape];check(!seenTapes.has(node.tape),'duplicate tape');seenTapes.add(node.tape);
    check(equal(t.signed_original_cube,cube)&&equal(t.prefix,prefix),'wrong signed leaf');
    const raw=whole.subarray(t.offset_bytes,t.offset_bytes+2*t.words);
    check(sha(raw)===t.raw_sha256,'wrong original leaf');
    const actual=replay(raw,cube);
    check(actual.nodes===t.words&&actual.conflicts===t.conflicts&&t.words===node.nodes,'source ordinal mismatch');return;
  }
  check(node.type==='cover'&&node.children.length===17,'incorrect split');
  const facts=new Set(cube),last=prefix.at(-1);
  for(let j=1;j<=17;j++){
    const child=prefix.concat(last+j),lit=277-2*(last+j),expected=makeGuard(root,child);
    inspect(node.children[j-1],child);
    check(equal(expected.filter(x=>!facts.has(x)),[lit]),'failed signed unit from earlier siblings');
    facts.add(-lit);
  }
  const edge=Array.from({length:17},(_,j)=>277-2*(last+j+1)).sort((a,b)=>a-b);
  check(equal(rows[node.positive_original_row-1],edge)&&edge.every(l=>facts.has(-l)),'original AP does not close cover');
}
inspect(1,meta.prefix);
check(seenNodes.size===meta.nodes.length&&seenTapes.size===meta.cases.length,'orphan evidence');
console.log(JSON.stringify({complete:true,id:1242,prefix:meta.prefix,original_AP_trees:seenTapes.size,original_words:meta.original_words,all_nodes:seenNodes.size,depends_on_cardinality:false,whole_case1242:false}));
