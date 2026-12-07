// Independent exhaustive finite-action check and scalar moving-strip calibration.
const feeds = [0,0,0,3,0,3,0,3,0,0,1,2,1,3,1,3,0,0,3,1,2,2,2,3,0,1,2,3];
function update(e,x) {
  const packed=(x<<2)|e;
  return ((packed^((packed<<1)|(packed<<2)))>>>2)&7;
}
function act(code,x) {
  return x ^ ((code&1) | (((code>>>(1+(x&1)))&1)<<1) | (((code>>>(3+(x&3)))&1)<<2));
}
function encode(image) {
  let code=image[0]&1;
  for(let x=0;x<2;x++) code|=((image[x]>>>1)&1)<<(1+x);
  for(let x=0;x<4;x++) code|=((image[x]>>>2)&1)<<(3+x);
  return code;
}
function sign(code) {
  let value=code>>>3, parity=0;
  while(value){parity^=1; value&=value-1;}
  return parity;
}
let actions=0, signs=0, fourth=0;
for(let c=0;c<128;c++){
  for(let e=0;e<4;e++){
    const image=Array.from({length:8},(_,x)=>update(e,act(c,x)));
    const next=encode(image);
    if(sign(next)!==(1^sign(c))) throw Error("Sign");
    signs++;
    for(let x=0;x<8;x++) {if(act(next,x)!==image[x]) throw Error("Action");actions++;}
  }
  if(!sign(c)) for(let x=0;x<8;x++) {
    if(act(c,act(c,act(c,act(c,x))))!==x) throw Error("Fourth power");
    fourth++;
  }
}
const sharp=[0];
for(let t=0;t<16;t++) sharp.push(update(t%2?2:0,sharp.at(-1)));
for(let t=0;t<8;t++) if(sharp[t]!==sharp[t+8]) throw Error("Period eight");
for(let p=1;p<8;p++) if(sharp.slice(0,8).every((x,t)=>x===sharp[t+p])) throw Error("Shorter period");
let samples=0, ticks=0;
for(let w=0;w<=18;w++) {
  const clock=28*4**Math.floor(w/3)*2**(w%3);
  const mask=(1<<w)-1;
  for(const seed of [0,1,2,5,0x1ff,0x224c1,0x213c9,0x3ffff]) {
    let state=((seed&mask)<<2)|feeds[0], phase=0;
    const initial=state;
    for(let t=0;t<clock;t++) {
      phase=phase===27?0:phase+1;
      state=((state^((state<<1)|(state<<2)))&(mask<<2))|feeds[phase];
    }
    if(state!==initial) throw Error("Physical clock at width "+w+" seed "+seed);
    samples++;ticks+=clock;
  }
}
console.log(JSON.stringify({actions,signs,even_fourth_power_cases:fourth,sharp_three_cells:sharp.slice(0,9),
  sharp_pair_input:[0,2],physical_clocks:samples,physical_steps:ticks,max_width:18,
  formula:"28 * 4^floor(w/3) * 2^(w mod 3)",old_clock:"28 * 2^w"},null,2));
