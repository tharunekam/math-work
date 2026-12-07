function potential(row) {
  const u=row&1,b=(row>>1)&1,e=(row>>2)&1;
  return [u+1-b,b+e+(u^b^e)];
}
function checkTriples() {
  let checked=0;
  for(let row=0;row<8;row++)for(let left=0;left<2;left++)for(let right=0;right<2;right++){
    const next=(((row<<1)|left)^(row|((row>>1)|(right<<2))))&7;
    const b=(row>>1)&1, defect=left^b, old=potential(row), now=potential(next);
    if(defect+old[0]>3*(1-b)+now[0]||defect+old[1]>3*b+now[1])
      throw Error("invalid local potential");
    checked++;
  }
  return checked;
}
function ring(width,rows,site,color) {
  let D=0,C=0;
  const mask=2**width-1;
  for(let i=0;i<rows.length;i++){
    const x=rows[i],l=(x<<1)|(x>>(width-1)),r=(x>>1)|((x&1)<<(width-1));
    if(((l^(x|r))&mask)!==rows[(i+1)%rows.length])throw Error("invalid orbit");
    const b=(x>>site)&1;
    D+=b^((x>>((site+width-2)%width))&1);C+=Number(b===color);
  }
  if(D!==3||C!==1)throw Error("invalid optimality witness");
  return {width,rows,site,color,mismatches:D,minority:C};
}
function prefix(N,onCheckpoint=()=>{}) {
  let row=1n,black=0,defects=0;
  const checkpoints=[];
  for(let t=0;t<N;t++){
    const mid=t<2?Number(row<<(BigInt(2-t))):Number((row>>BigInt(t-2))&7n);
    const b=(mid>>2)&1;
    black+=b;defects+=(mid&1)^b;
    row=(row<<2n)^((row<<1n)|row);
    if(defects>3*black+1||defects>3*(t+1-black)+2)throw Error("prefix bound");
    if(t===N-1||((t+1)&t)===0)checkpoints.push({N:t+1,black,white:t+1-black,defects});
    if((t+1)%65536===0)onCheckpoint(t+1);
  }
  return {N,black,white:N-black,defects,checkpoints};
}

const N=Number(process.argv[2]||524288);
console.log(JSON.stringify({localTransitions:checkTriples(),cycles:[ring(7,[1,67,100,63],0,0),ring(15,[381,17157,25996,15575,1873,18779,32584],5,1)],singleton:prefix(N)},null,2));
