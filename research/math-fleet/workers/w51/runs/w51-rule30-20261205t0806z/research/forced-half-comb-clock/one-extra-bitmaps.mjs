// The time direction is bit-sliced: bit t describes the state on a full physical
// front cycle at time t. This supplies a third, independent finite certificate.
export function matrixCheck(offset,width,P,sharpQ=null) {
  const B=BigInt(P),M=(1n<<B)-1n,R=[64,97,50,95];
  function tile(code,period){return BigInt(code)*(M/((1n<<BigInt(period))-1n));}
  const gate=k=>Array.from({length:28},(_,t)=>((R[t%4]>>((t+k)%7))&1)*(2**t)).reduce((x,y)=>x+y,0);
  let a=tile(gate(0),28),b=tile(gate(1),28);
  const cols=[];
  for(let j=0;j<width;j++){
    const inc=a|b,initial=Number(j===offset);
    let scan=inc;
    for(let k=1;k<P;k*=2)scan^=(scan<<BigInt(k))&M;
    let row=((scan<<1n)&M)^(initial?M:0n);
    const rotate=(row>>1n)|(BigInt(initial)<<(B-1n));
    if(rotate!==(row^inc))throw Error("Unverified cyclic wave");
    if(Number(row&1n)!==initial)throw Error("Incorrect initial bit");
    cols.push(row);b=a;a=row;
  }
  let live=M/127n,post=cols,sharpClock=[],firstSharp=null;
  const even=M/3n,odd=2n*even;
  for(let n=0;n<width;n++){
    const black=n%2?even:odd,white=n%2?odd:even;
    live &= (white|post[0]);
    if(sharpQ!==null){
      const remains=Number((live>>BigInt(7*sharpQ))&1n);
      sharpClock.push(remains);
      if(!remains&&firstSharp===null)firstSharp=n;
    }
    if(live===0n)return {offset,width,period:P,first_complete_tick:n,sharp_q:sharpQ,
      first_at_sharp_residue:firstSharp,sharp_steps:sharpClock};
    post=post.slice(0,-1).map((s,j)=>post[j+1]^(s|(j===0?black:post[j-1])));
  }
  throw Error("Uncovered first-hit residue");
}

import {readFileSync} from "node:fs";
const fixed=JSON.parse(readFileSync(new URL("./one-extra.json",import.meta.url),"utf8"));
const result=fixed.offsets.map(p=>matrixCheck(p.offset,p.width,p.cycle_ticks,p.offset===11?314090:p.offset===12?235594:null));
if(result.some((z,j)=>z.first_complete_tick!==fixed.offsets[j].maximum_delay))throw Error("Packed and scalar bounds disagree");
const text=JSON.stringify(result,null,2)+"\n";
if(process.argv[2]){if(readFileSync(process.argv[2],"utf8").replaceAll("\r\n","\n")!==text)throw Error("Receipt differs");}
else process.stdout.write(text);
