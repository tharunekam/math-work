'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib'),crypto=require('node:crypto');
function independentOriginal(formula){const n=279,edge=formula.filter(c=>c.every(x=>x>0)).map(c=>c.map(x=>x-1)),bit=Array.from({length:n},(_,i)=>1n<<BigInt(i)),neg=formula.filter(c=>c.every(x=>x<0)),mask=edge.map(c=>c.reduce((m,v)=>m|bit[v],0n)),pair=Array(n).fill(0n),triple=Array(n*n).fill(0n);let unit=0n;for(let r of neg){let c=r.map(x=>-x-1);if(c.length==1)unit|=bit[c[0]];else if(c.length==2){pair[c[0]]|=bit[c[1]];pair[c[1]]|=bit[c[0]]}else{if(c.length!=3)throw Error("arity");for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)triple[c[i]*n+c[j]]|=bit[c[3-i-j]]}}
return function(raw,g){const words=raw.length/2;if(!Number.isInteger(words))throw Error("framing");let cursor=0,b=0,f=0,k=0,depth=0;const rs=[];function paint(bs,x){if(bs&bit[x])throw Error("illegal red");let y=bs|pair[x];for(let p of rs)y|=triple[x*n+p];return y}function visit(rm,bs){if(cursor>=words)throw Error("tree exhausted");const e=(raw[2*cursor]|raw[2*cursor+1]<<8)-1;cursor++;if(!edge[e]||(mask[e]&rm))throw Error("edge");let forks=0;depth=Math.max(depth,rs.length);for(let x of edge[e])if(!(bs&bit[x])){const bb=paint(bs,x);rs.push(x);visit(rm|bit[x],bb);rs.pop();bs|=bit[x];forks++}if(forks===0)k++;else if(forks===1)f++;else b++}
let blue=unit,red=0n;for(let x of g)if(x<0)blue|=bit[-x-1];for(let x of g)if(x>0){blue=paint(blue,x-1);rs.push(x-1);red|=bit[x-1]}const nr=rs.length;visit(red,blue);if(cursor!==words)throw Error("surplus tape");return{nodes:cursor,conflicts:k,forced:f,branch:b,maxdepth:depth-nr}}}
const [original,folder,receipt]=process.argv.slice(2);
const file=fs.readFileSync(original),doc=JSON.parse(fs.readFileSync(receipt)),H=x=>crypto.createHash('sha256').update(x).digest('hex');
if(H(file)!==doc.original_sha256)throw Error('original SHA');
const n=279,orig=file.toString().trimEnd().split('\n').slice(1).map(l=>l.trim().split(/\s+/).map(Number).slice(0,-1)),rows=[];
for(let step=1;2*step<n;step++)for(let a=1;a+2*step<=n;a++)rows.push([-a,-a-step,-a-2*step]);
for(let step=1;16*step<n;step++)for(let a=1;a+16*step<=n;a++)rows.push(Array.from({length:17},(_,j)=>a+step*j));
const target=new Map(rows.filter(r=>r[0]>0).map((r,i)=>[r.join(','),i+1]));
const rank=orig.filter(r=>r[0]>0).map(r=>target.get(r.join(','))||0),verify=independentOriginal(rows);
for(const proof of doc.certificates){
  const src=doc.inputs[proof.id];
  const blob=fs.readFileSync(path.join(folder,src.path));
  const raw=src.path.endsWith('.gz')?zlib.gunzipSync(blob):blob;
  if(H(raw)!==src.raw_sha256)throw Error('source tape '+proof.id);
  for(let i=0;i<raw.length;i+=2){
    const id=rank[raw.readUInt16LE(i)-1];
    if(!id)throw Error('non-AP original row');
    raw.writeUInt16LE(id,i);
  }
  if(H(raw)!==proof.physical_sha256)throw Error('transport hash');
  const r=verify(raw,proof.kept);
  if(r.nodes!==proof.full_proof.nodes||r.conflicts!==proof.full_proof.conflicts)throw Error('replay');
  const row=proof.kept.map(v=>-Math.sign(v)*(280-Math.abs(v))).filter(v=>v!==-279);
  if(row.join()!==proof.reflected_original_clause.join())throw Error('row');
  console.log(proof.id,r.nodes,row.join(' '));
}
