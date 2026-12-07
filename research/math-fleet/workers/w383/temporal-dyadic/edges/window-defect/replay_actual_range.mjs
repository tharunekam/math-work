function replay(maxT=1306) {
  const origin=maxT+18,WIDTH=2*(maxT+16)+6;
  const G=[1],rot=x=>((x<<1)&65535)|(x>>>15);
  for(let i=0;i<15;i++){const x=G[i];G.push(x^rot(x)^rot(rot(x)));}
  const M=Array.from({length:16},(_,a)=>{
    const basis=Array.from({length:16},(_,s)=>{
      let v=0;for(let t=0;t<16;t++)v|=((G[15-((s-t+16)%16)]>>>((t-a+16)%16))&1)<<t;return v;
    });
    const table=new Uint16Array(65536);
    for(let i=1;i<65536;i++){const b=i&-i;table[i]=table[i^b]^basis[31-Math.clz32(b)];}
    return table;
  });
  const rows=[];let r=1n<<BigInt(origin);
  for(let t=0;t<=maxT+16;t++) {
    rows.push((r>>BigInt(origin-t)).toString(16));r=(r<<1n)^(r|(r>>1n));
  }
  const bit=(s,j)=>{if(j<0)return 0;const p=s.length-1-(j>>2);return p<0?0:(parseInt(s[p],16)>>(j&3))&1;};
  const words=new Uint16Array(WIDTH);
  for(let j=0;j<WIDTH;j++)for(let i=0;i<16;i++) words[j]|=bit(rows[i],j-2)<<i;
  const first=new Array(256).fill(-1);let all=0,stop=null,checked=0;
  for(let T=0;T<=maxT;T++){
    let actual=0,endpoint=0;
    for(let j=0;j<2*(T+16)+3;j++) {
      actual^=M[j&15][words[j+1]&words[j+2]];
      if(bit(rows[T],j)^bit(rows[T+16],j))endpoint^=M[j&15][32768];
    }
    if(actual!==endpoint||(actual&255)!==(actual>>>8))throw Error("invalid "+T);
    const b=actual&255;checked++;
    if(first[b]<0){first[b]=T;if(++all===256 && stop===null)stop=T;}
    for(let j=0;j<WIDTH;j++)words[j]=(words[j]>>>1)|(bit(rows[T+16],j-2)<<15);
  }
  return {offset:0,all_byte_values:all,first_complete_time:stop,windows_checked:checked,first_ages_by_byte:first};
}
console.log(JSON.stringify(replay(),null,2));
