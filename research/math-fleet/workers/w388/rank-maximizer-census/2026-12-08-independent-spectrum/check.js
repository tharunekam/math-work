function checkSpectrum(inputs, models, spectra){
  function gcd(a,b){if(a<0n)a=-a;if(b<0n)b=-b;while(b){let r=a%b;a=b;b=r}return a}
  function exp(a,n,p){let r=1n;for(;n;n>>=1n,a=a*a%p)if(n&1n)r=r*a%p;return r}
  const checked=new Set(),cert=models.primality;
  function prime(n){if(checked.has(n))return true;if(n<2n)return false;if(n<=100000n){for(let p=2n;p*p<=n;p++)if(n%p===0n)return false}else{
    let F=1n, known=new Set();for(const [v,e0,a0] of cert[String(n)]||[]){let p=BigInt(v),a=BigInt(a0),e=BigInt(e0);if(e<=0n||p>=n||known.has(p)||!prime(p)||exp(a,n-1n,n)!==1n||gcd(n,exp(a,(n-1n)/p,n)-1n)!==1n)return false;F*=p**e;known.add(p)}if((n-1n)%F||F*F<=n)return false}checked.add(n);return true}
  let results={};for(let [rank,input] of Object.entries(inputs)){
    let m=models.examples[rank],start=BigInt(input.firstStart),factors=[...m.smallPrimes.map(BigInt),...m.extraPrimeByOffset.map(x=>BigInt(x[1]))],rad=factors.reduce((p,q)=>p*q,1n);
    if(factors.length!==Number(rank)||new Set(factors).size!==factors.length||factors.some(p=>!prime(p))||String(rad)!==m.radical||m.extraPrimeByOffset.some(([d,p])=>(start+BigInt(d))%BigInt(p)))throw Error('Unsupported primes '+rank);
    const hits=Array.from({length:input.gap+1},(_,i)=>i).filter(i=>factors.every(p=>(start+BigInt(i))%p));if(String(hits)!=='0,'+input.gap)throw Error('Unverified physical gap '+rank);
    let joins=[new Map()],seen=new Set(['']);const cubes=input.cylinders.map(x=>new Map(x.fixed));
    for(const cube of cubes){let before=joins.slice();for(let a of before){if([...cube].some(([p,v])=>a.has(p)&&a.get(p)!==v))continue;let b=new Map([...a,...cube]);let key=[...b].sort((x,y)=>x[0]-y[0]).join(';');if(!seen.has(key)){joins.push(b);seen.add(key)}}}
    joins.shift();joins.sort((x,y)=>y.size-x.size);let exact=[],totals=new Map(),P=BigInt(input.period);
    const isSub=(a,b)=>[...a].every(([p,v])=>b.get(p)===v);for(const j of joins){let n=P/[...j.keys()].reduce((k,p)=>k*BigInt(p),1n);for(let [stronger,size] of exact)if(isSub(j,stronger))n-=size;if(n<0n)throw Error('negative atom');if(!n)continue;exact.push([j,n]);let hs=input.cylinders.filter((_,i)=>isSub(cubes[i],j)).map(c=>c.holes),d=Math.max(...hs.map(x=>x.length)),lead=hs.filter(x=>x.length===d),cts=new Map();for(let hole of lead.flat())cts.set(hole,1+(cts.get(hole)||0));let key=[d,lead.length,[...cts.values()].reduce((k,v)=>k+v*v,0)].join(',');totals.set(key,(totals.get(key)||0n)+n)}
    if(totals.size!==spectra[rank].length)throw Error('spectrum keys '+rank);for(let s of spectra[rank]){let key=[s.degree,s.leading,s.variance].join(',');if(totals.get(key)*BigInt(s.density[1])!==P*BigInt(s.density[0]))throw Error('spectrum mass '+rank)}
    results[rank]={rank:+rank,gap:input.gap,cylinders:cubes.length,intersections:joins.length,positiveAtoms:exact.length,components:totals.size,verifiedGapEndpoints:hits};
  }
  return {ranks:results,verifiedPrimeNumbers:checked.size,verifiedPocklingtonCertificates:Object.keys(cert).length}
}
if(typeof module!=='undefined'&&require.main===module){
  const fs=require('node:fs'),path=require('node:path');
  const root=process.argv[2];
  if(!root)throw Error('Pass the path of the rank-maximizer-census directory.');
  const read=name=>JSON.parse(fs.readFileSync(path.join(root,name),'utf8'));
  process.stdout.write(JSON.stringify(checkSpectrum(read('physical-starts.json'),read('first-witnesses.json'),read('multiplicity-spectrum.json')),null,2)+'\n');
}
