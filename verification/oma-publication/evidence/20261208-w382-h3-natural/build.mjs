/** Replace finite certificate strings with their exact natural values and checked Lean data. */
import { createHash } from 'node:crypto';
import { readFileSync, writeFileSync } from 'node:fs';

const sourceHash = '865b1621ead27f25c8be70e2974ca2d41436668868375d30f50013f1ae33fbb2';
const resultHash = 'b73fec0567ca5d2f1c77578c259ac1691678649c8814437702987ea321f71451';
const sha = value => createHash('sha256').update(value).digest('hex');

function transform(source){
const opt="set_option maxHeartbeats 0 in\nset_option maxRecDepth 131072 in\n";
const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
function numeral(word){let n=0n;for(let i=word.length-1;i>=0;i--){const digit=alphabet.indexOf(word[i]);if(digit<0)throw Error("alphabet");n=n*64n+BigInt(digit)}let replay=n;for(const c of word){if(Number(replay%64n)!==alphabet.indexOf(c))throw Error("digit-order");replay/=64n}return "0x"+n.toString(16)}
const tokens=(expr)=>expr.match(/\(|\)|\.[A-Za-z]+|[a-z]+\d+|\d+/g);
function tree(expr,grammar){const ts=tokens(expr);let p=0;function read(){if(ts[p++]!=="(")throw Error("open");const tag=ts[p++];const a=[];for(const type of grammar[tag]||[]){a.push(type==="expr"?read():ts[p++])}if(ts[p++]!==")")throw Error("close "+tag);return {tag,a}}const t=read();if(p!==ts.length)throw Error("extra");return t}
const reader=`private def readPrefix (width : Nat) : Nat → Nat → Prefix × Nat
  | 0, bits => (.value ((bits >>> 1) % 2^width), bits >>> (width+1))
  | depth+1, bits =>
      if bits % 2 = 1 then (.value ((bits >>> 1) % 2^width), bits >>> (width+1))
      else
        let (left, next) := readPrefix width depth (bits >>> 1)
        let (right, rest) := readPrefix width depth next
        (.fork left right, rest)

`;
let s=source.replace(/def base64Digit[\s\S]*?(?=def variable)/,reader);let tableCount=0;
s=s.replace(/^private def (geometry|weights) : Prefix := (.*)$/gm,(_,name,expr)=>{
const t=tree(expr,{".fork":["expr","expr"],".value":["arg"]});
function size(n){return n.tag===".value"?Number(n.a[0]):Math.max(size(n.a[0]),size(n.a[1]))}
const width=BigInt(size(t)).toString(2).length;
function encode(n){if(n.tag===".value")return {v:(BigInt(n.a[0])<<1n)|1n,bits:width+1,depth:0};const l=encode(n.a[0]),r=encode(n.a[1]);return {v:(l.v<<1n)|(r.v<<BigInt(l.bits+1)),bits:1+l.bits+r.bits,depth:1+Math.max(l.depth,r.depth)}}
const enc=encode(t);function bind(n,code){if(n.tag===".value"){if(code%2n!==1n||((code>>1n)%2n**BigInt(width))!==BigInt(n.a[0]))throw Error(name+" leaf");return code>>BigInt(width+1)}if(code%2n!==0n)throw Error(name+" fork");return bind(n.a[1],bind(n.a[0],code>>1n))}if(bind(t,enc.v)!==0n)throw Error(name+" tail");tableCount++;return `private def ${name} : Prefix := (readPrefix ${width} ${enc.depth} 0x${enc.v.toString(16)}).1`});if(tableCount!==2)throw Error("prefix table count");
const leaves=new Map([...s.matchAll(/^def (rows\d+) := decode (\d+) 0 \(bitStream "([A-Za-z0-9_-]+)"\)$/gm)].map(m=>[m[1],{n:m[2],packed:numeral(m[3])}]));if(leaves.size!==121)throw Error("leaves");
s=s.slice(0,s.indexOf("def rows000"))+s.slice(s.indexOf("end FourTermInterval.Portable23",s.indexOf("def rows000")));
const leafHelpers=`private def certifiedLeaf (n bits : Nat) (ok : (decode n 0 bits).all accepts = true) :
    {s : Shelf // SafeShelf s} :=
  ⟨.leaf (decode n 0 bits), family_of_check ok⟩

private def certifiedFork (pivot : Nat) (a b : {s : Shelf // SafeShelf s}) :
    {s : Shelf // SafeShelf s} :=
  ⟨.fork pivot a.val b.val, a.property, b.property⟩

`;
s=s.replace(/^private def verifiedShelf : Shelf := (.*)\nprivate theorem shelf_ok : SafeShelf verifiedShelf := [^\n]*/m,(_,expr)=>{const t=tree(expr,{".fork":["arg","expr","expr"],".leaf":["arg"]});let chunks=[],used=new Set;function build(node,depth){if(node.tag===".leaf"){const key=node.a[0],q=leaves.get(key);if(!q||used.has(key))throw Error("unknown leaf");used.add(key);return `(certifiedLeaf ${q.n} ${q.packed} (by decide +kernel))`}const body=`(certifiedFork ${node.a[0]} ${build(node.a[1],depth+1)} ${build(node.a[2],depth+1)})`;if(depth===4){const key="shelfGroup"+chunks.length;chunks.push(opt+`private def ${key} : {s : Shelf // SafeShelf s} :=\n  ${body}\n`);return key}return body}const root=build(t,0);if(used.size!==121)throw Error("coverage");return leafHelpers+chunks.join("\n")+"\nprivate def checkedShelf : {s : Shelf // SafeShelf s} :=\n  "+root+"\n\nprivate def verifiedShelf : Shelf := checkedShelf.val\nprivate theorem shelf_ok : SafeShelf verifiedShelf := checkedShelf.property"});
const packetHelper=`private def checkedBlock {p t : Nat} (rows prior bits : Nat)
    (ok : (unpackProfiles p rows prior bits).all (Profile.accepts p t) = true) : Checked p t :=
  packet _ ok

`;let total=0;for(const name of ["even12","even13","even14","odd12","odd13"]){const record=new RegExp(`private def ${name}Batch(\\d+) : Checked (\\d+) (\\d+) :=\\n  packet \\(unpackProfiles (\\d+) (\\d+) (\\d+) \\(Portable23.bitStream "([A-Za-z0-9_-]+)"\\)\\) \\(by decide \\+kernel\\)`,"g");const a=[...s.matchAll(record)];if(!a.length)throw Error("no "+name);const start=s.indexOf(opt+"private def "+name+"Batch000"),end=s.indexOf(opt+"private theorem "+name+"Complete");if(start<0||end<start)throw Error("slice");
let chunks=[],names=[];for(let i=0;i<a.length;i+=16){const group=a.slice(i,i+16),gname=name+"Group"+names.length;names.push(gname);const rows=group.map(m=>`    checkedBlock ${m[5]} ${m[6]} ${numeral(m[7])} (by decide +kernel)`);chunks.push(opt+`private def ${gname} : List (Checked ${a[0][2]} ${a[0][3]}) := [\n`+rows.join(",\n") + "]\n");}const combined=`private def ${name}Packets : List (Checked ${a[0][2]} ${a[0][3]}) :=\n  [${names.join(", ")}].flatten\n\n`;s=s.slice(0,start)+(name==="even12"?packetHelper:"")+chunks.join("\n")+"\n"+combined+s.slice(end);total+=a.length;}if(total!==335||s.includes('"'))throw Error("remaining data "+total);return s}

const original = readFileSync(process.argv[2]);
if (sha(original) !== sourceHash) throw new Error('The original H3 source has changed');
const input = original.toString('utf8');
const grouped = transform(input);
const result = grouped
  .replace('private def certifiedLeaf (n bits : Nat) (ok : (decode n 0 bits).all accepts = true) :',
    'private def certifiedLeaf (n bits : Nat) (ok : (decode n 0 bits).all accepts = true := by decide +kernel) :')
  .replace('    (ok : (unpackProfiles p rows prior bits).all (Profile.accepts p t) = true) : Checked p t :=',
    '    (ok : (unpackProfiles p rows prior bits).all (Profile.accepts p t) = true := by decide +kernel) : Checked p t :=')
  .replace(/(certifiedLeaf \d+ 0x[a-f0-9]+) \(by decide \+kernel\)/g, '$1')
  .replace(/(checkedBlock \d+ \d+ 0x[a-f0-9]+) \(by decide \+kernel\)/g, '$1');
const theorem = 'theorem OMA.solution :';
if (input.slice(input.indexOf(theorem)) !== result.slice(result.indexOf(theorem))) {
  throw new Error('The original registered theorem or proof tail changed');
}
if (sha(result) !== resultHash || Buffer.byteLength(result) !== 518127 || result.includes('"')) {
  throw new Error('Unexpected serialized candidate');
}
writeFileSync(process.argv[3], result);
console.log(JSON.stringify({ originalSha256: sourceHash, resultSha256: resultHash, bytes: Buffer.byteLength(result),
  checkedDualStreams: 121, checkedProfileStreams: 335, checkedPrefixTrees: 2 }));
