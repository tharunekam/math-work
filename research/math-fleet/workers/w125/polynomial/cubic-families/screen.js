"use strict";
// Search the first primitive cubic degree left open by the constant-digit leading test.
function cubicScan(bound, k) {
  const X=10n**BigInt(k), cube=X**3n, mod=30030;
  const sq=new Uint8Array(mod);
  for (let i=0;i<mod;++i) sq[i*i%mod]=1;
  function root(n) {
    let t=1n<<BigInt(Math.ceil(n.toString(2).length/2));
    for (;;) { const v=(t+n/t)/2n; if (v>=t) return t; t=v; }
  }
  let total=0, residuePass=0;
  const hits=[];
  for (const a of [4,10,20]) {
    for (let b=-bound;b<=bound;++b) {
      if (!b) continue;
      let c=-bound;
      while ((a+b+c)%3 !== 0) ++c;
      let n=(BigInt(a)*cube+BigInt(b)*X+BigInt(c))/3n;
      let m=n*(n+1n)/2n;
      for (;c<=bound;c+=3) {
        ++total;
        const ds=m.toString();
        let prev=ds.charCodeAt(0), residue=0;
        for(let i=1;i<ds.length;++i) {
          const next=ds.charCodeAt(i);
          residue=(10*residue+Math.abs(next-prev))%mod;
          prev=next;
        }
        if(sq[(8*residue+1)%mod]) {
          ++residuePass;
          let d=0n;
          for(let i=1;i<ds.length;++i)
            d=d*10n+BigInt(Math.abs(ds.charCodeAt(i)-ds.charCodeAt(i-1)));
          const z=8n*d+1n,t=root(z);
          if(t*t===z) hits.push({a,b,c,n:String(n),input:String(m),j:String((t-1n)/2n),output:String(d)});
        }
        ++n; m+=n;
      }
    }
  }
  return {bound,k,leading_numerators:[4,10,20],zero_b_excluded:true,
          total, square_residue_candidates:residuePass, hits};
}

console.log(JSON.stringify(cubicScan(999,12),null,2));
