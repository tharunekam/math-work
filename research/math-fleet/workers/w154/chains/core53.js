(() => {
  const U = 3475355n, V = 3473408n;
  function prime(q) {
    for (let p=3n;p*p<=q;p+=2n) if(q%p===0n) return false;
    return q>=3n && q%2n===1n;
  }
  function check(bits) {
    const den=1n<<BigInt(bits), lowerNum=U*(den-1n), lowerDen=V*den;
    const stack=[[1n,1n,[]]]; let nodes=0;
    while(stack.length) {
      const [n,d,path]=stack.pop(); nodes++;
      if(n*V>=d*U) continue;
      if(n*lowerDen>=d*lowerNum)
        return {bits,empty:false,nodes,path:path.map(String),weight:[String(n),String(d)]};
      const qmax=(lowerNum*d+lowerDen*n)/(lowerNum*d-lowerDen*n);
      const add=q=>{if(prime(q)) stack.push([n*(q+1n),d*q,[...path,q]]);};
      if(path.length) {
        for(let v=2n*path[path.length-1];v-1n<=qmax;v*=2n) add(v-1n);
      } else {
        for(let q=3n;q<=qmax;q+=2n) add(q);
      }
    }
    return {bits,empty:true,nodes};
  }
  let bits=1;while(!check(bits).empty) bits++;
  let e=8n, a=23n, s=e/2n, power=1n<<BigInt(bits);
  let left=((1n<<a)+1n)*(53n**e+1n)*(53n**s)*(power-1n);
  let right=(1n<<a)*53n**e*(53n**s-2n)*power;
  let core=[3n,5n,7n,13n,127n,211n,421n];
  let num=core.reduce((v,p)=>v*(p+1n),1n), den=core.reduce((v,p)=>v*p,1n);
  if(left>=right || num*U!==2n*den*V) throw Error("balance test");
  const input={aMin:Number(a),eMin:Number(e),headValuationMin:Number(s)};
  const out={core:core.map(Number),target:[String(U),String(V)],previous:check(bits-1),
             gap:check(bits),input,comparison:left<right};
  if(typeof process!=="undefined") process.stdout.write(JSON.stringify(out,null,2)+"\n");
  return out;
})()
