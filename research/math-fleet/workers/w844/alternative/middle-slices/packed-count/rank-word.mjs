import {readFileSync} from "node:fs";
import {prepare,lowerBound,weighted} from "../replay.mjs";

// Construct all suffix sums of the 32-bit field counts by one small division.
function rankAccessor(words,S) {
  const base=0x100000000n, modulus=base-1n;
  const hex=Array.from(words).reverse().map(w=>w.toString(16).padStart(8,"0")).join("");
  let packed=BigInt("0x"+hex);
  const full=(1n<<BigInt(S))-1n;
  for(const w of [1n,2n,4n,8n,16n]){
    const mask=full/((1n<<w)+1n);
    packed=(packed&mask)+((packed>>w)&mask);
  }
  const suffixes=packed/modulus,total=Number(packed%modulus);
  return n=>{
    const q=Math.floor(n/32),r=n%32;
    const complete=q?total-Number((suffixes>>BigInt(32*(q-1)))&modulus):0;
    let word=(r?(words[q]&((0xffffffff>>>(32-r)))):0)>>>0;
    let partial=0;
    while(word){word=(word&(word-1))>>>0;partial++}
    return complete+partial;
  };
}

function replayRankWord(endpoint, rows, threshold=64) {
  const pre=prepare(endpoint);
  let accessors=0,lookups=0,physicalFields=0,ordinaryRows=0;
  const checked=[];
  for(const {end,length:S,blocks,delta} of rows){
    const start=end-blocks*S;
    let rowValue=0;
    for(let A=start;A<end;A+=S){
      const words=new Uint32Array(S/32).fill(0xffffffff);
      for(const {p,w,a,positive,negative} of pre.primes){
        if(Math.floor(w/(2*A+1))<=p)break;
        if(p>=17){
          const cut=t=>Math.max(a,Math.min(pre.y+1,Math.floor(w/(2*t+1))+1));
          const u=cut(A+S),v=cut(A);
          const groups=[positive,negative].map(js=>{
            const low=lowerBound(js,u),high=lowerBound(js,v),whole=low-lowerBound(js,a);
            return {js,low,high,whole};
          });
          const calls=groups.reduce((n,t)=>n+t.high-t.low+Number(t.whole>0),0);
          if(calls>=threshold){
            const rank=rankAccessor(words,S);
            accessors++;physicalFields+=S/32;
            let sign=1;
            for(const {js,low,high,whole} of groups){
              let part=whole?whole*rank(S):0;
              lookups+=Number(whole>0);
              for(let k=low;k<high;k++){part+=rank(Math.floor((Math.floor(w/js[k])+1)/2)-A);lookups++}
              const expected=weighted(words,S,A,w,a,u,v,js);
              if(part!==expected)throw Error("Wrong weighted rank at "+[A,S,p,sign]);
              rowValue+=sign*part;
              sign=-sign;
            }
          } else {
            rowValue+=weighted(words,S,A,w,a,u,v,positive)-weighted(words,S,A,w,a,u,v,negative);
            ordinaryRows++;
          }
        }
        const first=((p-(2*A+1)%p)*((p+1)/2))%p;
        for(let i=first;i<S;i+=p)words[i>>>5]&=~(1<<(i&31));
      }
    }
    if(rowValue!==delta)throw Error("Incorrect signed checkpoint at "+end);
    checked.push({end,delta:rowValue});
  }
  return {threshold,accessors,lookups,physicalFields,ordinaryRows,checked};
}
const tables=JSON.parse(readFileSync(new URL("../checkpoints.json",import.meta.url),"utf8"));
console.log(JSON.stringify(replayRankWord(4,tables[4].slice(0,30)),null,2));
