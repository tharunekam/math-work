export function certificate(stop,M=512,first=3,D=1229,bits=96) {
  const Q=1n<<BigInt(bits);
  const up=(a,b)=>(a+b-1n)/b;
  let levels=[Array(D+1).fill(0n),Array(D+1).fill(0n)];
  levels[0][0]=Q;
  let inverse=Q, loss=0n, transitions=0, discarded=0;
  const history=[];
  for(let j=M-1;j>=first;j--) {
    const charge=j+1, denominator=125n*BigInt(j);
    inverse=up(inverse*denominator,denominator-139n);
    const future=[levels[0].slice(),levels[1].slice()];
    for(let par=0;par<2;par++) for(let cost=0;cost<=D;cost++) {
      let weight=levels[par][cost];
      if(weight===0n) continue;
      for(let k=1,total=cost+charge;;k++,total+=charge) {
        transitions++;
        weight=up(weight*139n,denominator*BigInt(k));
        const next=(par+k)%2;
        if(next===stop && 5*total+12*charge>5*D) {
          loss+=up(weight*inverse,Q);
          discarded++;
          break;
        }
        if(total>D) throw Error('retained modulus exceeds bound');
        future[next][total]+=weight;
      }
    }
    levels=future;
    if(j%32===0 || j===first) history.push({j,ratio:String(inverse),loss:String(loss)});
  }
  return {M,low:first,D,bits,stopParity:stop,scale:String(Q),upper:String(loss),transitions,first_discarded:discarded,history};
}
console.log(JSON.stringify({lower:certificate(0),upper:certificate(1)}));
