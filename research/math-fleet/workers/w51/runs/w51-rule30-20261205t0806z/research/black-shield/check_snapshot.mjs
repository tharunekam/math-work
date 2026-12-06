function checkSnapshots(){
  // The state stores independent booleans in order of increasing physical x.
  // The enumerated driver is black through the ninth tick.
  const delayTable = 2532057211249924428745007303538695746464128788785444815046181721198331359663192265011993421871455937333658809871367147987574920924730656609976548116942866n;
  let seed = 0xdcc8941e;
  function random(){
    seed ^= seed << 13;
    seed ^= seed >>> 17;
    seed ^= seed << 5;
    return seed >>> 0;
  }
  function pack(bits, start, width){
    let answer=0n;
    for(let j=width-1; j>=0; --j) answer=(answer<<1n)|BigInt(bits[start+j]);
    return answer;
  }
  const widths=[...Array(33).keys(),63,127];
  const delayCounts=Array(10).fill(0);
  let samples=0, observations=0;
  for(let trial=0; trial<1024; ++trial){
    const start=Array.from({length:150},()=>random()&1);
    const prefix=Number(pack(start,0,7));
    const delay=Number((delayTable>>BigInt(4*prefix))&15n);
    ++delayCounts[delay];
    let physical=start;
    for(let t=0;t<delay;++t){
      physical=Array.from({length:physical.length-1},(_,j)=>
        (j===0 ? 1 : physical[j-1]) ^ (physical[j]|physical[j+1]));
    }
    for(const w of widths){
      let x=pack(start,0,w+11);
      for(let t=0;t<delay;++t) x=((x<<1n)|1n)^(x|(x>>1n));
      const finite=(x>>2n)&((1n<<BigInt(w))-1n);
      const expected=pack(physical,2,w);
      if(finite!==expected) throw Error("snapshot mismatch");
      samples++;
      observations+=w;
    }
  }
  if(delayCounts.some(v=>v===0))throw Error("untested delay");
  return {seed:"dcc8941e",rows:1024,widths,delayCounts,samples,observations};
}

console.log(JSON.stringify(checkSnapshots(),null,2));
