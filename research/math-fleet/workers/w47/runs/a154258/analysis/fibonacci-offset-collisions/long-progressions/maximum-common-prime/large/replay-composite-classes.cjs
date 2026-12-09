const check=(limit)=>{
  function gcd(a,b){while(b){const c=a%b;a=b;b=c;}return a;}
  const examples=[], small=[], hist={one:0,two:0}, ranks=[];
  for(let M=1;M<=limit;M++){
    const fib=[];let a=0,b=1%M;
    do {fib.push(a);[a,b]=[b,(a+b)%M]}while(a!==0||b!==1%M);
    const period=fib.length;const f=n=>fib[n%period];let r=1;while(f(r)!==0)r++;
    const T=r/gcd(r,6);const start=j=>(f(6*j+11)+f(3*j+4)**2)%M;
    const expected=[...new Set([2%M,start(3*T-2)])].sort((a,b)=>a-b);
    const actual=new Set();
    for(let j=0;j<period;j++){
      if((f(6*j+12)===0)!==((j+2)%T===0))throw Error('bad step rank '+M);
      if(start(j)!==start(j+2*T))throw Error('period failure '+M);
      if(f(6*j+12)===0){
        const expectedHere=(((j+2)/T)%2===0)?2%M:start(3*T-2);
        if(start(j)!==expectedHere)throw Error('wrong parity phase '+M);
        actual.add(start(j));
      }
    }
    const found=[...actual].sort((a,b)=>a-b);if(found.join()!=expected.join())throw Error('missing residue');
    hist[found.length===1?'one':'two']++;
    const row={M,period,r,T,residues:expected};
    ranks.push(row);
    if(found.length===1)small.push(M);
    if([1,2,3,4,5,6,7,8,12,16,20,24,30,32,44,60,65,77,84,100,105,210,256,420,1000,2000,3000].includes(M))examples.push(row);
  }
  return {limit,hist,coincident_moduli:small,examples,all:ranks};
};
console.log(JSON.stringify(check(3000),null,2));
