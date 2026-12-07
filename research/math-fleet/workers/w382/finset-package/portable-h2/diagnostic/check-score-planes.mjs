/** Check the complete masked-score upper bound with bulk arithmetic on truth columns. */
import {readFileSync} from "node:fs";
import {createHash} from "node:crypto";
const source=readFileSync(process.argv[2],"utf8");
const stages=["bottom","middle","top"].map((name,i)=>{
 const start=source.indexOf("def "+name+" : Array Nat := #[");
 if(start<0)throw Error("Missing "+name);
 const rows=source.slice(start,source.indexOf("]",start)).match(/0x[0-9a-f]+/g).map(BigInt);
 if(rows.length!==[624,586,128][i])throw Error("Wrong "+name+" size");return {rows};
});
function validatePlanes(stages) {
 const [bottom,middle,top]=stages.map(s=>s.rows);
 const cap=new Uint8Array(4096);
 for(let w=1;w<4096;w++){let ok=true;for(let d=1;d<4;d++)if(w&(w>>>d)&(w>>>(2*d))&(w>>>(3*d)))ok=false;if(ok)cap[w]=1+cap[w&(w-1)];}
 for(let p=1;p<4096;p*=2)for(let w=0;w<4096;w++)if(w&p)cap[w]=Math.max(cap[w],cap[w^p]);
 function assemble(rows,step){let a=rows.slice();while(a.length>1){const n=a.length/2;for(let j=0;j<n;j++)a[j]=a[2*j]|(a[2*j+1]<<BigInt(step));a.length=n;step*=2;}return a[0];}
 function field(row,i,b){return Number((row>>BigInt(i*b))&((1n<<BigInt(b))-1n));}
 function increment(c,x){if(x.length===0)return [c];return [x[0]^c,...increment(c&x[0],x.slice(1))];}
 function add(x,y){if(!x.length)return y;if(!y.length)return x;return [x[0]^y[0],...increment(x[0]&y[0],add(x.slice(1),y.slice(1)))];}
 function compare(x,y,c){for(let i=0;i<Math.max(x.length,y.length);i++){const a=x[i]??0n,b=y[i]??0n,d=a^b;c=(c^(c&d))|(b&d);}return c;}
 const layouts=[[[11,11],[12,10],[10,12],[5,12,5]],[[11,12],[12,11],[5,12,6],[6,12,5],[8,8,7]]],receipts=[];
 for(let family=0;family<2;family++){
  const width=22+family,domain=(1n<<BigInt(2**width))-1n,decoded=[];
  for(let b=0;b<4;b++){
    const low=bottom.map(row=>assemble(Array.from({length:64},(_,i)=>BigInt((field(row,i,4)>>>b)&1)),1));
    const mid=middle.map(row=>assemble(Array.from({length:32},(_,i)=>low[field(row,i,10)]),64));
    decoded.push(assemble(Array.from({length:2**(width-11)},(_,i)=>mid[field(top[family*64+(i>>>6)],i&63,10)]),2048));
  }
  const cache=new Map();
  function physical(start,len){
    const key=start*32+len;
    if(cache.has(key))return cache.get(key);
    const stride=2**start,ones=(1n<<BigInt(stride))-1n,planes=[];
    for(let b=0;b<4;b++){
      let v=assemble(Array.from({length:2**len},(_,m)=>(cap[m]&(1<<b))?ones:0n),stride);
      for(let depth=start+len;depth<width;depth++)v|=v<<BigInt(2**depth);
      planes.push(v);
    }
    cache.set(key,planes);return planes;
  }
  const uniform=13+family;
  const number=Array.from({length:4},(_,b)=>(uniform&(1<<b))?domain:0n);
  let cover=compare(number,decoded,domain),tests=1;
  for(const cuts of layouts[family]){
    let sum=[],offset=0;for(const len of cuts){sum=add(sum,physical(offset,len));offset+=len;}
    if(offset!==width)throw Error("Physical partition width");
    cover|=compare(sum,decoded,domain);tests++;
  }
  if(cover!==domain)throw Error("Uncovered local mask in width "+width);
  receipts.push({width,covered_masks:2**width,decoded_bitplanes:4,comparisons:tests,physical_blocks:cache.size,decoded });
 }
 return receipts;
}
const begin=Date.now();
const domains=validatePlanes(stages).map(({decoded,...result})=>({...result,plane_checksums_hex_text:
 decoded.map(p=>createHash("sha256").update(p.toString(16)).digest("hex"))}));
console.log(JSON.stringify({domains,milliseconds:Date.now()-begin},null,2));
