function check() {
  const T=160000,W=87870,origin=T+33;
  let row=1n<<BigInt(origin);
  for(let t=0;t<T;t++) row=(row<<1n)^(row|(row>>1n));
  const mask=(1n<<BigInt(W))-1n,rows=[];
  for(let i=0;i<=32;i++){
    rows.push((row>>BigInt(origin-T-i))&mask);
    row=(row<<1n)^(row|(row>>1n));
  }
  const d=rows[0]^rows[16],first=(d&-d).toString(2).length-1;
  if(first!==87867)throw Error("singleton period frontier mismatch");
  const strings=rows.map(x=>x.toString(16));
  function word(j){
    let x=0;
    for(let t=0;t<16;t++){
      const h=strings[t],v=parseInt(h[h.length-1-(j>>2)]||"0",16);
      x|=((v>>(j&3))&1)<<t;
    }return x;
  }
  const powers=[1],rot=x=>((x<<1)&65535)|(x>>>15);
  for(let t=1;t<16;t++){const x=powers[t-1];powers.push(x^rot(x)^rot(rot(x)));}
  const basis=Array.from({length:16},(_,a)=>Array.from({length:16},(_,s)=>{
    let b=0;for(let t=0;t<16;t++) b|=((powers[15-((s-t+16)%16)]>>>((t-a+16)%16))&1)<<t;return b;
  }));
  const M=(a,x)=>{let w=0;while(x){const k=31-Math.clz32(x&-x);w^=basis[a&15][k];x&=x-1;}return w;};
  let acc=0,count=1,last={width:0,prev:0,current:65535},previous=word(0);
  for(let w=1;w<first;w++){
    const current=word(w);
    acc ^= M(w,previous&current);
    const endpoint=M(w+1,previous)^M(w+1,current)^M(w+2,current);
    if(acc!==endpoint)throw Error("direct/endpoint mismatch at "+w);
    if(!acc){count++;last={width:w,previous,current};}
    previous=current;
  }
  const drive=word(first-2),white=word(first-1);
  if(white!==0||drive.toString(2).replace(/0/g,"").length%2!==1)throw Error("not a true doubling");
  return {time:T,first_differing_column_after_16:first,driver_word:drive,driver_weight:drive.toString(2).replace(/0/g,"").length,preceding_word:white,first_32_bit_word_first_half:word(first),number_of_zero_cuts:count,last_zero_cut:last,stationary_coordinate_check:true};
}

console.log(JSON.stringify(check(), null, 2));
