import { readFileSync } from 'node:fs';
import { gunzipSync } from 'node:zlib';
import { createHash } from 'node:crypto';
import verifier from '../../../zero/direct/verify_847.cjs';
import { pricingRule } from './scan.mjs';

// The original W114 Huffman and sparse-price cursors are both advanced even
// when an earlier certified replacement prunes a descendant. Skipping price
// reconstruction changes neither cursor nor the independently checked edges.
const asJSON = x => x <= BigInt(Number.MAX_SAFE_INTEGER) ? Number(x) : x.toString();
const ceil = (a,b) => (a+b-1n)/b;
function unbase64(s){
  const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];
  for(let i=0;i<s.length;i+=4){
    const n=(chars.indexOf(s[i])<<18)|(chars.indexOf(s[i+1])<<12)|
      ((s[i+2]==="="?0:chars.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:chars.indexOf(s[i+3]));
    a.push((n>>>16)&255);if(s[i+2]!=="=")a.push((n>>>8)&255);if(s[i+3]!=="=")a.push(n&255);
  }
  return a;
}
function readVar(byte){
  let x=0n,p=0n;
  for(;;){const b=byte();if(b===undefined)throw Error("Truncated ULEB128");x+=BigInt(b&127)<<p;
    if(b<128)return x;p+=7n;}
}
class Reader {
  constructor(packet, checker, position) {
    this.checker=checker;
    this.meta=packet.header;this.cut=unbase64(packet.cut);this.sparse=unbase64(packet.sparse);
    this.books=this.meta.books;
    if(position){this.bit=position.bit;this.byte=position.byte;this.index=position.index;this.next=position.next;}
    else {this.bit=0;this.byte=0;this.index=0;this.next=-1;this.advance();}
  }
  position(){return {bit:this.bit,byte:this.byte,index:this.index,next:this.next};}
  advance(){
    if(this.byte===this.sparse.length){this.next=-1;return;}
    const before=this.next;
    this.next=before+1+Number(readVar(()=>this.sparse[this.byte++]));
  }
  bits(n){
    let a=0;
    for(let i=0;i<n;++i){if(this.bit>=this.meta.bit_length)throw Error("Truncated cutoff stream");
      a=2*a+((this.cut[this.bit>>3]>>(7-(this.bit&7)))&1);this.bit++;}
    return a;
  }
  symbol(id){
    const book=this.books[id];let c=0,first=0,start=0;
    for(const count of book.counts){
      c=2*c+this.bits(1);
      if(c-first>=0&&c-first<count)return book.symbols[start+c-first];
      first=2*(first+count);start+=count;
    }
    throw Error("Invalid Huffman symbol");
  }
  step(st,parentZ) {
    if (st.c !== 0) throw Error("Expected a zero-three boundary");
    const twice=6n*st.X.reduce((product,f)=>product*BigInt(f),1n),D=BigInt(st.D);
    if(st.level<=0)throw Error("Zero-level witness");
    if(D>=twice)return {terminal:true,children:[]};
    const gap=twice-D,id=this.index++;
    let mode=0,hcode=0,literal=null;
    if(this.next===id){
      const op=Number(readVar(()=>this.sparse[this.byte++]));
      mode=op%4;hcode=Math.floor(op/4);
      if(mode===3){
        const mask=readVar(()=>this.sparse[this.byte++]);literal=[];
        const n=st.X.length+(st.c?1:0);
        for(let i=0;i<n;++i)literal.push(mask&(1n<<BigInt(i))?readVar(()=>this.sparse[this.byte++]):0n);
        if(mask>>BigInt(n))throw Error("Invalid literal mask");
      }
      this.advance();
    }
    const h0=[1024n,4n*(BigInt(st.b)+1n),ceil(128n*BigInt(st.X.length+st.c+1)*twice,gap)].reduce((a,b)=>a>b?a:b);
    const H=h0*[1n,16n,256n][hcode],scale=1n<<BigInt(Math.max(24,ceil(twice,gap).toString(2).length+23));
    let z;const tag=this.symbol(0);
    if(tag===0)z=BigInt(st.b)+1n;
    else if(tag===1)z=H;
    else if(tag===2){if(parentZ===null)throw Error("Missing parent cutoff");z=BigInt(parentZ);}
    else if(tag===3){
      const mask=BigInt(this.symbol(1)),u=this.symbol(2),offset=u%2?-(u+1)/2:u/2;
      const j=st.c?this.bits(st.c.toString(2).length):0;
      if(j>st.c||mask>>BigInt(st.X.length))throw Error("Invalid factor code");
      let factor=3n**BigInt(j);for(let i=0;i<st.X.length;++i)if(mask&(1n<<BigInt(i)))factor*=BigInt(st.X[i]);
      const k=Math.max(1,ceil(twice,gap*factor).toString(2).length)+offset;
      if(k<1)throw Error("Invalid binary exponent");z=factor<<BigInt(k);
    }else if(tag===4)z=readVar(()=>this.bits(8));else throw Error("Unknown cutoff type");
    const xs=st.X.map(BigInt);
    const children=this.checker.successor(BigInt(st.b),D,xs,z)
      .map(([b,d,factors])=>({level:st.level-1,b:asJSON(b),c:0,D:d.toString(),X:factors.sort((a,b)=>a<b?-1:a>b?1:0).map(asJSON)}))
      .sort((a,b)=>BigInt(a.b)<BigInt(b.b)?-1:1);
    return {z:asJSON(z), children};
  }
}


if (process.argv.length !== 5) {
  throw Error('Usage: node check-forest.mjs ORIGINAL_BOUNDARIES.gz ORIGINAL_POLICY.json COMPLETE_SOURCE.lean');
}
const blob = bytes => createHash('sha1').update('blob ' + bytes.length + '\0').update(bytes).digest('hex');
const expected = ['350c28f5c300e217bc5a2e1af6e0a35f9ad192ca', '9c250b5134eac4519d92b26c869b4afc2397b604',
  '1b3985e50498631e397e37f39416d84b1b78d6ef'];
const files = process.argv.slice(2).map((file, i) => {
  const bytes = readFileSync(file);
  if (blob(bytes) !== expected[i]) throw Error('Unexpected input ' + file);
  return bytes;
});
const roots = gunzipSync(files[0]).toString('utf8').trim().split('\n').map(line => JSON.parse(line));
const arithmetic = verifier.arithmetic(files[2].toString('utf8'));
const reader = new Reader(JSON.parse(files[1].toString('utf8')), arithmetic);
const propose = pricingRule(arithmetic);
let originalNodes = 0, remaining = 0, edges = 0, proposedAt = 0;
const factors = new Set(), certificates = [], changedSubtrees = [];
for (const row of roots) {
  Object.assign(reader, row.begin);
  const before = originalNodes, retainedBefore = remaining;
  function visit(state, cutoff, pruned) {
    const preorder = row.preorder + originalNodes - before;
    ++originalNodes;
    if (state.c !== 0 || state.level <= 0 || String(state.b) !== String(state.X.at(-1))) throw Error('Invalid state');
    const factorsKey = state.X.join('/');
    if (factors.has(factorsKey)) throw Error('Repeated factor set at ' + preorder);
    factors.add(factorsKey);
    const witness = reader.step(state, cutoff);
    if (!pruned) {
      ++remaining;
      if (witness.children.length) {
        ++proposedAt;
        const price = propose(state, 262144n);
        if (price?.type === 'bound') {
          certificates.push({preorder, state, ...price});
          pruned = true;
        } else {
          edges += witness.children.length;
        }
      }
    }
    for (const child of witness.children) visit(child, witness.z, pruned);
  }
  visit(row.state, row.parentZ, false);
  if (originalNodes-before !== row.rows || Object.keys(row.end).some(k => reader.position()[k] !== row.end[k])) {
    throw Error('Original subtree or cursor mismatch at ' + row.preorder);
  }
  if (remaining-retainedBefore !== row.rows) {
    changedSubtrees.push({preorder: row.preorder, original: row.rows, retained: remaining-retainedBefore});
  }
}
if (edges !== remaining-roots.length || originalNodes !== 365544 || roots.length !== 4958) {
  throw Error('Incorrect forest totals');
}
console.log(JSON.stringify({roots: roots.length, originalNodes, distinctFactorSets: factors.size, remaining,
  edges, proposedAt, replacements: certificates.length,
  certificatesSHA256: createHash('sha256').update(JSON.stringify(certificates)).digest('hex'),
  changedSubtrees, arithmetic: arithmetic.metrics}, null, 2));
