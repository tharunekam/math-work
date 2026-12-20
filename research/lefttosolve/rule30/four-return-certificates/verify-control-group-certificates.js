'use strict';
// Verify a lower bound by hand-checkable generator words and successive orbits.
// The verifier uses no Schreier generators or membership sifting.
function check(certificate) {
  const w=certificate.width, length=certificate.word_length,n=2**w;
  const identity=Array.from({length:n},(_,i)=>i), maps=[],inverses=[];
  const compose=(a,b)=>b.map(x=>a[x]);
  function input(word){
    if(!Number.isSafeInteger(word)||word<0||word>=3**length)throw Error('invalid control');
    return identity.map(initial=>{
      let v=Array.from({length:w},(_,i)=>initial>>i&1),c=word;
      for(let t=0;t<length;t++){
        const m=c%3;c=Math.floor(c/3);
        v=v.map((b,j)=>b^(j===0?Number(m!==0):j===1?(v[0]|Number(m===2)):(v[j-2]|v[j-1])));
      }
      return v.reduce((s,b,j)=>s+(b<<j),0);
    });
  }
  for(const r of certificate.recipes){
    let f=('input' in r)?input(r.input):identity, word=('input' in r)?r.tail:r.word;
    for(const a of word){if(!Number.isInteger(a)||!a||Math.abs(a)>maps.length)throw Error('not an earlier generator');
      f=compose((a>0?maps:inverses)[Math.abs(a)-1],f);}
    if(new Set(f).size!==n)throw Error('not a bijection');
    const b=new Array(n);f.forEach((x,j)=>{b[x]=j;});maps.push(f);inverses.push(b);
  }
  const lowerOrbits=[];
  for(let j=0;j<n;j++){
    const gs=maps.filter(g=>{for(let a=0;a<j;a++)if(g[a]!==a)return false;return true;});
    const seen=new Set([j]),stack=[j];
    while(stack.length){const x=stack.pop();for(const g of gs){if(!seen.has(g[x])){seen.add(g[x]);stack.push(g[x]);}}}
    lowerOrbits.push(seen.size);
  }
  let exponent=0;for(let j=0;j<w;j++)exponent+=2**(j%2)*(2*4**Math.floor(j/2)+1)/3;
  const lower=lowerOrbits.reduce((a,b)=>a*BigInt(b),1n);
  if(lower!==(1n<<BigInt(exponent)))throw Error('constructive orbit sizes fall short of the Pascal bound');
  return{width:w,word_length:length,physical_control_generators:maps.length,lower_bound:lower.toString(),pascal_upper_exponent:exponent,orbit_sizes:lowerOrbits};
}
if(typeof module!=='undefined'&&require.main===module){
  const fd=require('node:fs'),cs=JSON.parse(fd.readFileSync(process.argv[2],'utf8'));
  console.log(JSON.stringify(cs.map(check),null,2));
}
