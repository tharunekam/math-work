'use strict';
function fourCellClock(word,initial) {
  let row=Array.from({length:4},(_,j)=>(initial>>j)&1),out=0,place=1;
  for(let t=0;t<8;t++){
    const incoming=word%3;word=Math.floor(word/3);
    out+=place*(row[3]?2:row[2]);place*=3;
    row=[row[0]^Number(incoming!==0),row[1]^(row[0]|Number(incoming===2)),row[2]^(row[1]|row[0]),row[3]^(row[2]|row[1])];
  }
  return [out,row.reduce((s,b,j)=>s+(b<<j),0)];
}
function run(){
  const images=new Uint8Array(32768*16);
  for(let f=0;f<32768;f++)for(let x=0;x<16;x++){
    let out=x;
    for(let j=0;j<4;j++)out^=((f>>((1<<j)-1+(x%2**j)))&1)<<j;
    images[16*f+x]=out;
  }
  function product(g,f) {
    let h=0;for(let j=0;j<4;j++)for(let x=0;x<2**j;x++)h|=((images[16*g+images[16*f+x]]>>j)&1)<<((1<<j)-1+x);
    return h;
  }
  function allowed(f){
    const parity=(j,prefix,bits)=>{let s=0;for(let k=0;k<4;k++)s^=(f>>((1<<j)-1+prefix+k*(1<<bits)))&1;return s};
    return parity(2,0,0)===0 && parity(3,0,1)===0 && parity(3,1,1)===0;
  }
  const words=new Set,generators=[],growth=[],actions=new Set,ordering={};
  for(let w=0;w<3**8;w++)for(let x=0;x<16;x++)words.add(fourCellClock(w,x)[0]);
  let closed=new Set([0]);
  for(const w of [...words].sort((a,b)=>a-b)){
    let f=0;
    for(let j=0;j<4;j++)for(let x=0;x<2**j;x++) f|=((fourCellClock(w,x)[1]>>j)&1)<<((1<<j)-1+x);
    for(let x=0;x<16;x++)if(images[16*f+x]!==fourCellClock(w,x)[1])throw Error('encoding');
    if(!allowed(f))throw Error('parity');
    actions.add(f);
    if(closed.has(f))continue;
    generators.push(f);const q=[...closed];
    for(let i=0;i<q.length;i++)for(const h of generators){
      const z=product(h,q[i]);if(!closed.has(z)){closed.add(z);q.push(z);}
    }
    growth.push({ternary_word:w,code:f,generated_order:closed.size});
  }
  for(let f=0;f<32768;f++)if(allowed(f)!==closed.has(f))throw Error('parity comparison');
  for(const f of closed){
    let g=f,order=1;
    while(g!==0){g=product(g,g);order*=2;if(order>16)throw Error('failed permutation power');}
    ordering[order]=(ordering[order]||0)+1;
  }
  return{word_length:8,distinct_input_words:words.size,distinct_one_block_maps:actions.size,closure_size:closed.size,growth,order_histogram:ordering,triangular_codes_checked:32768};
}
if(typeof module!=='undefined'&&require.main===module)console.log(JSON.stringify(run(),null,2));
