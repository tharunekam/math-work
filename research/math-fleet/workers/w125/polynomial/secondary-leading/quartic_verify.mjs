function checkQuartic(k, linearBound=2000, constantBound=30000) {
  const root = function root(n) { if(n<2n) return n; let a=1n<<BigInt((n.toString(2).length+1)>>1), b; while((b=(a+n/a)/2n)<a) a=b; return a; };
  const sq = x => {const r=root(x); return r*r===x};
  const differences = s => {let out=''; for(let i=1;i<s.length;i++) out+=Math.abs(s.charCodeAt(i)-s.charCodeAt(i-1));return out||'0'};
  const tau=10n**18n;
  const inv=-(tau-1n)/9n;
  const constants=[];
  for(let p=-constantBound;p<=constantBound;p++){
    const w=BigInt(p)*BigInt(p+3)/2n;
    const residue=(w*inv%tau+tau)%tau;
    const digits=String(residue).padStart(18,'0');
    if((w-9n*residue)/tau!==-BigInt(digits[0])) throw Error('unresolved 10-adic tail');
    if(sq(8n*BigInt(differences(digits))+1n)) constants.push(p);
  }
  const shapes=[[4,-5],[10,-2],[10,2],[20,-1],[20,1]];
  const x=10n**BigInt(k), x2=x*x, x4=x2*x2;
  const lastFour=new Set();
  for(let i=0;i<1250;i++) lastFour.add((i*(i+1)/2)%625);
  const mod=1001n;
  const square1001 = new Set(Array.from({length:1001},(_,i)=>i*i%1001));
  let evaluated=0;
  const hits=[];
  for(const p of constants){
    for(const [a,b] of shapes){
      const base=BigInt(11*a)*x4+BigInt(b)*x2+11n*BigInt(p);
      for(let g=-linearBound;g<=linearBound;g++){
        if(!g || (11*(a+p)+b+g)%3 || (b+(k%2?-g:g))%11) continue;
        const numerator=base+BigInt(g)*x;
        if(numerator%33n) throw Error('nonintegral test');
        const n=numerator/33n, m=n*(n+1n)/2n;
        const s=String(m); evaluated++;
        if(!lastFour.has(Number(differences(s.slice(-5)))%625)) continue;
        const disc=8n*BigInt(differences(s))+1n;
        if(square1001.has(Number(disc%mod)) && sq(disc)) hits.push([a,b,g,p,k]);
      }
    }
  }
  return {k,evaluated,passedConstant:constants.length,hits};
}

const rows=[];
for (let k=88; k<110; k++) rows.push(checkQuartic(k));
console.log(JSON.stringify(rows, null, 2));
