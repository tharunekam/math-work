import {readFileSync} from "node:fs";

const witness=JSON.parse(readFileSync(new URL("./positive-square-208.json",import.meta.url),"utf8"));
const cells=new Uint8Array(witness.side**2);
const raw=[];
for (const [tag,x,y,w,h] of witness.normalizedPlacements) {
  const k=-tag, small=2*k-1,large=2*k;
  if (Math.min(w,h)!==k || Math.max(w,h)!==2*k) throw Error("Invalid domino");
  if (w>h) {
    raw.push([small,2*x,2*y,small,large],[large,2*x+small,2*y,large+1,large]);
  } else {
    raw.push([small,2*x,2*y,large,small],[large,2*x,2*y+small,large,large+1]);
  }
}
raw.sort((a,b)=>a[0]-b[0]);
if (JSON.stringify(raw)!==JSON.stringify(witness.placements)) throw Error("Raw lift changed");
let mask=0n;
for (const [k,x,y,w,h] of raw) {
  const bit=1n<<BigInt(k-1);
  if (mask&bit || Math.min(w,h)!==k || Math.max(w,h)!==k+1 ||
      x<0 || y<0 || x+w>witness.side || y+h>witness.side) throw Error("Invalid original rectangle");
  mask|=bit;
  for (let j=y;j<y+h;j++) for(let i=x;i<x+w;i++) if(cells[j*witness.side+i]++) throw Error("Overlap");
}
if(!cells.every(x=>x===1) || mask.toString(16)!==witness.rawMask) throw Error("Incomplete square");

function floorRoot(n) {
  let v=BigInt(Math.floor(Math.sqrt(Number(n))));
  while ((v+1n)**2n<=n) v++;
  while (v*v>n) v--;
  return v;
}
const firstN=raw.at(-1)[0], side=witness.side, two=[];
for(let N=BigInt(firstN);N<=1000000n;N++) {
  const remainder=N*(N+1n)*(N+2n)/3n-BigInt(side)**2n;
  if(remainder<0n)continue;
  const s=floorRoot(remainder);
  if(s>0n && !(s%2n) && s*s===remainder)two.push([Number(N),Number(s)]);
}
const three=[];
for(let n=firstN;n<=160;n++) {
  const remainder=n*(n+1)*(n+2)/3-side**2;
  for(let b=2;2*b*b<=remainder;b+=2){
    const c=Math.round(Math.sqrt(remainder-b*b));
    if(c%2===0 && c*c+b*b===remainder)three.push([n,b,c]);
  }
}
console.log(JSON.stringify({occupied:cells.length,labels:raw.length,mask:mask.toString(16),two,three},null,2));
