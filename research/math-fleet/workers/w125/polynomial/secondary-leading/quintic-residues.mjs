function verifyQuintics() {
  const pairs=[[4,-5],[10,-2],[10,2],[20,-1],[20,1]];
  const mods=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199];
  const table = mods.map(p=>new Set(Array.from({length:p},(_,x)=>x*x%p)));
  function differences(word) {
    const edges=Array(word.length-1);
    for(let j=1;j<word.length;j++)edges[j-1]=Math.abs(word.charCodeAt(j)-word.charCodeAt(j-1));
    return BigInt(edges.join("") || "0");
  }
  function square(n) {
    if(n<0n)return false;if(n<2n)return true;
    let x=1n<<(BigInt(n.toString(2).length+1)/2n);
    while(true){const y=(x+n/x)/2n;if(y>=x)return x*x===n;x=y;}
  }
  let count=0;const uneliminated=[], cut=Array(mods.length).fill(0), lows={};
  const ten12=10n**12n,inv9=(8n*ten12+1n)/9n;
  for(const [a,b] of pairs){
    const ns=[];
    for(let c=-1000;c<=1000;c++){
      const n=3n*BigInt(c)-BigInt(a);
      const low=(n*(n+3n)/2n*inv9%ten12+ten12)%ten12;
      const d=differences(low.toString().padStart(12,"0"));
      if(square(8n*d+1n))ns.push(c);
    }
    lows[a]=ns;
    for(let k=110;k<132;k++){
      const X=10n**BigInt(k);
      for(let j=-32;j<=32;j++)for(const c of ns){
        const num=11n*BigInt(a)*(X**5n-1n)+BigInt(b)*(X**3n-X)+33n*(BigInt(j)*X+BigInt(c));
        if(num%33n)throw Error("integer index");
        const n=num/33n, Z=8n*differences((n*(n+1n)/2n).toString())+1n;
        const bad = mods.findIndex((p,i)=>!table[i].has(Number(Z%BigInt(p))));
        if(bad<0)uneliminated.push([a,b,c,j,k,square(Z)]);else cut[bad]++;
        count++;
      }
    }
  }
  return {count,uneliminated,lows,moduli:mods,eliminated:cut};
}

const result=verifyQuintics();
if(result.count!==114400 || result.uneliminated.some(row=>row[5])) throw Error("unexpected exact square");
console.log(JSON.stringify(result,null,2));
