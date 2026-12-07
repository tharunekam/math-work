import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import { literalBytes } from '../root/read-lean.mjs';
const read = path => readFileSync(new URL(path,import.meta.url),'utf8');
const main = read('candidate.lean');
const base = read('../root/candidate.lean');
const frozen = JSON.parse(read('frozen.json'));
const sizes = JSON.parse(read('../root/source.json')).decoders;
const hash = text => createHash('sha256').update(text).digest('hex');
if(hash(main)!==frozen.source_sha256||hash(base)!==frozen.baseline_sha256) throw Error('Source identity');

function verify(upper,base,literalBytes,sizes){let opts={...sizes,roots:13748},data=literalBytes(upper,opts),reference=literalBytes(base,sizes);for(let name of Object.keys(sizes))if(name!=='roots'&&JSON.stringify(data[name])!==JSON.stringify(reference[name]))throw Error('changed '+name);let physRoots=(function recovery(b){const head=[];for(let i=0;i<=1063;i++){let v=0;for(let j=5;j>=0;j--)v=v*256+b.units[6*i+j];head.push(Math.floor(v/131072)%16384)}let cat=[];for(let i=1062;i>=0;i--){let pos=head[i],size=b.roots[pos++],distance=0,shift=0;for(;;){let digit=b.roots[pos++];distance+=(digit&127)*2**shift;if(digit<128)break;shift+=7}let cnt=b.roots[pos++],before=distance?cat[i+distance]:[],row=Array.from({length:size},(_,k)=>before[k]||0);for(let j=0;j<cnt;j++){let a=b.roots[pos++],c=b.roots[pos++];row[a]|=1<<c;row[c]|=1<<a}if(pos!==head[i+1])throw Error('boundary '+i);cat[i]=row}return cat})(reference);function take(bit,w){let acc=0n;for(let j=0;j<w;j++)acc|=BigInt((data.roots[(bit+j)>>>3]>>>((bit+j)&7))&1)<<BigInt(j);return acc}let descriptor=BigInt('0x'+upper.match(/let descriptor := \(0x([0-9a-f]+) >>>/)[1]),mult=BigInt('0x'+upper.match(/private def multiplier : Nat := 0x([0-9a-f]+)/)[1]),diag=BigInt('0x'+upper.match(/private def diagonal : Nat := 0x([0-9a-f]+)/)[1]),mapAt=Number(upper.match(/let entry := byte data.shapes \((\d+) \+/)[1]),rawAt=Number(upper.match(/bitsAt data.shapes \((\d+) \+ 21\*entry\)/)[1]);let compared=0,nonempty=0;for(let i=0;i<1063;i++){let header=take(95*i,95),size=Number(header&31n),codes=header>>5n,g=physRoots[i];if(size!==g.length)throw Error('vertex order '+i);let bits=0n;for(let j=0;j<21;j++){let d=Number((descriptor>>BigInt(21*j))&2097151n),width=d&7,offset=(d>>>3)&127,choice=Number((codes>>BigInt(offset))&((1n<<BigInt(width))-1n)),id=data.roots[mapAt+(d>>>10)+choice],row=take(rawAt+21*id,21);if(row)nonempty++;bits|=(row<<BigInt(22*j))|(((row*mult)&diag)<<BigInt(j))}for(let j=0;j<484;j++){let row=Math.floor(j/22),col=j%22,orig=(((g[row]||0)>>>col)&1);if(Number((bits>>BigInt(j))&1n)!==orig)throw Error('root bit mismatch '+i+','+j);compared++}}if(!upper.includes('def headerAt (data : Bytes) (unit : Nat) := bitsAt data.header (48*unit) 48'))throw Error('header implementation');return{roots:1063,directed_bits:compared,nonempty_rows:nonempty,other_tables:6,upper_bytes:data.roots.length}}

const result = verify(main,base,literalBytes,sizes);
if(JSON.stringify(result)!==JSON.stringify(frozen.full_tree_equivalence)) throw Error('Physical matrix equality');
console.log(JSON.stringify(result));
