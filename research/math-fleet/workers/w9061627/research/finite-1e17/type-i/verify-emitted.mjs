// Read the exact submitted Lean text and independently execute its packed
// certificate binary search and tuple dispatch on all canonical survivors.
import { readFileSync } from "node:fs";
import { createHash } from "node:crypto";

function auditEmitted(lean,indices) {
  const fld=(n,w,i)=>(n>>BigInt(w*i))&((1n<<BigInt(w))-1n);
  const dic=[...lean.slice(lean.indexOf("private def tupleGroup"),lean.indexOf("def certificate (found")).matchAll(/^  \| (\d+) => (0x[0-9a-f]+)$/gm)].map((m,i)=>{
    if(Number(m[1])!==i) throw Error("group order");
    return BigInt(m[2]);
  });
  const blocks=new Map();
  for(const m of lean.matchAll(/private def certificatesPiece(\d+) : CertTree :=\s+\.packed (\d+) (\d+) (0x[0-9a-f]+|\d+) (\d+) (0x[0-9a-f]+|\d+) (\d+)/g)) {
    const [,id,base,keyBits,keys,valueBits,vals,count]=m;
    if(blocks.has(id)) throw Error("duplicate leaf");
    const kb=Number(keyBits),vb=Number(valueBits),K=BigInt(keys),V=BigInt(vals),B=BigInt(base);
    const rows=Array.from({length:Number(count)},(_,i)=>[278460n*(B+fld(K,kb,i))+1n,Number(fld(V,vb,i))]);
    for(let i=1;i<rows.length;++i) if(rows[i][0]<=rows[i-1][0]) throw Error("unsorted native leaf");
    blocks.set(id,rows);
  }
  const treeLine=lean.match(/^def certificates : CertTree := (.*)$/m)?.[1];
  if(!treeLine) throw Error("missing certificate tree");
  const token=/\s*\(\.node (\d+) \((\d+),(\d+),(\d+),(\d+)\)|\s*certificatesPiece(\d+)|\s*\)/gy;
  let leaves=0,nodes=0;
  function parse() {
    const m=token.exec(treeLine);if(!m)throw Error("malformed node");
    if(m[6]) {const rows=blocks.get(m[6]);if(!rows)throw Error("bad leaf "+m[6]);++leaves;return {rows};}
    if(!m[1])throw Error("unexpected close");
    const p=BigInt(m[1]),tuple=m.slice(2,6).map(BigInt),left=parse(),right=parse();
    const close=token.exec(treeLine);if(!close||close[0].trim()!==")")throw Error("unclosed node");
    ++nodes;return {p,tuple,left,right};
  }
  const tree=parse();
  if(token.lastIndex!==treeLine.length||leaves!==blocks.size)throw Error("tree does not consume all leaf definitions");
  function lookup(p) {
    let t=tree;
    while(!t.rows) {if(p===t.p)return t.tuple;t=p<t.p?t.left:t.right;}
    let start=0,count=t.rows.length;
    for(let fuel=9;fuel>0&&count>0;--fuel) {
      const half=Math.floor(count/2),mid=start+half,[key,code]=t.rows[mid];
      if(key===p) {
        if(code%2===0)return [BigInt(code/2),0n,0n,0n];
        const i=Math.floor(code/2),v=fld(dic[Math.floor(i/32)],42,i%32);
        return [0n,v%4096n,(v>>12n)%2048n,v>>23n];
      }
      if(p<key)count=half;else {start=mid+1;count-=half+1;}
    }
    throw Error("no native lookup for "+p);
  }
  const report={checked:0,unit:0,proper_factor:0,positive_type_i:0,leaves,nodes,dictionary_groups:dic.length};
  for(const k of indices) {
    const p=278460n*BigInt(k)+1n,[c,a,d,f]=lookup(p);++report.checked;
    if(p===1n){++report.unit;continue}
    if(c>1n&&c<p&&p%c===0n){++report.proper_factor;continue}
    const m=5n*a*d,N=a*m+1n;
    if(a<=0n||d<=0n||f<=0n||N%f!==0n||(p+f)%m!==0n)throw Error("native certificate rejected for "+p);
    const e=N/f,C=(p+f)/m,h=C*e-a,x=a*h*d*p,y=a*C*d,z=h*C*d;
    if(x<=0n||y<=0n||z<=0n||5n*x*y*z!==p*(x*y+x*z+y*z))throw Error("invalid native fraction "+p);
    ++report.positive_type_i;
  }
  return report;
}
const bytes=readFileSync(process.argv[2]), keys=readFileSync(process.argv[3]);
const hash=x=>createHash("sha256").update(x).digest("hex");
if(hash(bytes)!=="e04a0f5cb84028499b2411dfb7126aaec195e35bdc9f13b7db048495f48eed22" ||
   hash(keys)!=="ab16bd55c0f7ffd1cc06eaf61ee43c1290c28ec524ddb924c4780ebf1b074b77")throw Error("unrecognized source or canonical index file");
console.log(JSON.stringify(auditEmitted(bytes.toString("utf8"),keys.toString("ascii").trim().split("\n"))));
