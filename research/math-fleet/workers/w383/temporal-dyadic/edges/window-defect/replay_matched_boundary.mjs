const rot = w => ((w << 1) & 65535) | (w >>> 15);
const green = [1];
for (let i=1; i<16; i++) {
  const old = green[i-1];
  green.push(old ^ rot(old) ^ rot(rot(old)));
}
const phases = Array.from({length:16}, (_,s)=>s);
function tableAt(offset) {
  return phases.map(s=>phases.reduce((out,t)=>
    out | (((green[15-((s+16-t)%16)] >>> ((t+16-offset)%16)) & 1) << t),0));
}
const kernels=phases.map(tableAt);
function sourceResponse(j, temporal) {
  let out=0;
  for(let s=0;s<16;s++) if ((temporal>>>s)&1) out ^= kernels[j%16][s];
  return out;
}
const width=53562;
const keep=(1n<<BigInt(width))-1n;
let row=1n, returned;
const words=new Uint16Array(width);
const cut=71609;
for(let time=0;time<=cut+16;time++) {
  if(time===cut) returned=row;
  if(time===cut+16) { if(row!==returned) throw Error("prefix did not return"); break; }
  if(time>=cut) {
    let bits=row; const phase=1<<(time%16);
    for(let j=0;j<width;j+=32) {
      const block=Number(bits & 0xffffffffn);
      for(let h=0;h<32&&j+h<width;h++) if((block>>>h)&1) words[j+h] |= phase;
      bits>>=32n;
    }
  }
  row=((row<<2n)^((row<<1n)|row))&keep;
}
const left={};
let acc=0;
for(let j=0;j<53561;j++) {
  acc ^= sourceResponse(1+j,words[j]&words[j+1]);
  if(j+1>=53451) left[j+1]=acc;
}
let r=1n, rightWords=Array(7).fill(0);
for(let t=0;t<16;t++) {
  for(let j=0;j<7;j++) rightWords[j]|=Number((r>>BigInt(j))&1n)<<t;
  r=(r^((r<<1n)|(r<<2n)))&127n;
}
const right={};
acc=0;
for(let j=0;j<6;j++) {acc ^=sourceResponse(2+j,rightWords[j]&rightWords[j+1]);right[j+1]=acc;}
const matches=[];
for(let l=53452;l<=53561;l++) for(let r=4;r<=6;r++) if(left[l]===right[r])matches.push([l,r]);
const response=left[53452]^right[4];
if(left[53451]!==0||right[3]!==0||response!==0x3c3c||left[53541]!==right[4]||left[53541]!==0xeeee)throw Error("identity");
const result={seed:1,age:cut,period:16,width,scope:"Numerical independent check of all 53,561 directly summed physical left-prefix products and first six right products; all output phases",left_words:Object.fromEntries([53450,53451,53452,53540,53541].map(j=>[j,words[j]])),right_words:rightWords,left_responses:Object.fromEntries([53451,53452,53541].map(j=>[j,left[j]])),right_responses:right,nearby_joint:response,matched_joint:left[53541]^right[4],matches};
console.log(JSON.stringify(result,null,2));
