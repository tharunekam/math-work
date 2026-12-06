// node check.cjs /path/to/authentic/canonical-roster.json
'use strict';
const fs=require('node:fs'),path=require('node:path'),crypto=require('node:crypto');
const sha=x=>crypto.createHash('sha256').update(x).digest('hex');
function orig(){const a=[];for(let d=1;2*d<278;d++)for(let s=1;s+2*d<=278;s++)a.push([-s,-s-d,-s-2*d]);for(let d=1;16*d<278;d++)for(let s=1;s+16*d<=278;s++)a.push(Array.from({length:17},(_,j)=>s+j*d));for(let d=1;d<=139;d++)a.push([-(279-2*d),-(279-d)]);return a.concat([[-278],[-277],Array.from({length:15},(_,i)=>262+i)])}
function independentOriginal(formula){const n=278,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}

function validateStructure(m, rows, roster) {
  const requireProof = (v,s) => { if (!v) throw Error(s) };
  const equal = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const named = [...m.joins, ...m.leaves], index = new Map(named.map(x=>[x.address,x]));
  requireProof(index.size === named.length, 'duplicate address');
  const actual = roster[m.original_historical_id], excluded=new Set(m.removed_historical_literals);
  requireProof(equal(actual,m.original_guard) && equal(actual.filter(x=>!excluded.has(x)),m.stronger_root),'roster guard');
  requireProof(m.removed_historical_literals.every(x=>actual.includes(x)),'removed literal was not present');
  let visited=0, joins=0, leaves=0, hints=0;
  function check(address,guard) {
    const t=index.get(address);
    requireProof(t && equal(t.guard,guard),'branch guard '+address);
    requireProof((new Set(guard)).size===guard.length && !guard.some(x=>guard.includes(-x)),'invalid guard');
    visited++;
    if (t.path) { requireProof(t.path===address+'.u16.b64','path'); leaves++; return }
    joins++;
    const opts=t.ordered_options, row=rows[t.positive_original_row-1];
    requireProof(row && row.every(x=>x>0) && opts.length && opts.every(x=>row.includes(x)) && (new Set(opts)).size===opts.length,'edge '+address);
    const neg=guard.slice();
    for(const x of opts) { check((address==='root'?'':address+'-')+x,[...neg,x]); neg.push(-x) }
    requireProof(equal(neg,t.all_blue),'uncovered remainder');
    const bits=new Int8Array(279); for(const x of neg) bits[Math.abs(x)]=Math.sign(x);
    for(let j=0;j<t.positive_hints.length;j++){
      const id=t.positive_hints[j],r=rows[id-1]; requireProof(r && id>0,'invalid hint');
      const open=r.filter(x=>bits[Math.abs(x)]===0);
      requireProof(!r.some(x=>bits[Math.abs(x)]===Math.sign(x)) && open.length===(j===t.positive_hints.length-1?0:1),'non-unit hint '+id+' at '+address);
      if (open.length) bits[Math.abs(open[0])]=Math.sign(open[0]);
    }
    requireProof(t.positive_hints.length>0,'no contradiction'); hints+=t.positive_hints.length;
  }
  check('root',m.stronger_root);
  requireProof(visited===named.length && joins===m.joins.length && leaves===m.leaves.length && hints===m.all_blue_positive_hints,'unreachable record / hint count');
  return {joins,leaves,hints};
}
const m=JSON.parse(fs.readFileSync(path.join(__dirname,'complete1694.json'),'utf8'));
const roster=fs.readFileSync(process.argv[2]); const rows=orig();
const formula='p cnf 278 21602\n'+rows.map(x=>x.join(' ')+' 0\n').join('');
if(sha(formula)!==m.formula_sha256||sha(roster)!==m.canonical_roster_sha256)throw Error('original source mismatch');
const structure=validateStructure(m,rows,JSON.parse(roster));const validate=independentOriginal(rows);
let words=0,conflicts=0;
for(const leaf of m.leaves){
  const b=Buffer.from(fs.readFileSync(path.join(__dirname,leaf.path),'utf8').trim(),'base64');
  if(sha(b)!==leaf.raw_sha256)throw Error('tape mismatch '+leaf.address);
  const v=validate(b,leaf.guard); if(v.nodes!==leaf.words||v.conflicts!==leaf.conflicts)throw Error('replay mismatch '+leaf.address);
  words+=v.nodes;conflicts+=v.conflicts;
}
if(words!==m.ordinal_words||conflicts!==m.conflicts)throw Error('aggregate mismatch');
console.log(JSON.stringify({id:m.original_historical_id,...structure,words,conflicts,accepted:true}));
