// Exact rational counts and integer exponent bounds for scalar chart covering.
const assert = (v, s) => { if (!v) throw Error(s); };
const mod = (x,p) => (x%p+p)%p;
let checkedPairs=0, switching=0, highOrder=0;
for (const p of [19,31,43,61]) {
  for (let stamp=0;stamp<17;stamp++) {
    const charts=Array.from({length:9},(_,j)=>({a:2*j+1,b:j*j+stamp,selected:[]}));
    const byH=Array.from({length:p},()=>new Set());
    for (let j=0;j<charts.length;j++) for(let h=0;h<p;h++) {
      if ((h*(j+1)+stamp+3*j)%13>7) continue;
      byH[h].add(mod(charts[j].a*h+charts[j].b,p));
    }
    // Greedily peel pair-disjoint scalar graphs, allowing h overlaps and crossings.
    const rem=byH.map(s=>new Set(s));const chosen=[];
    for(const j of [5,3,7,0,1,2,8,6,4]) {
      const C=charts[j];const dom=[];
      for(let h=0;h<p;h++){
        const y=mod(C.a*h+C.b,p);
        if(rem[h].delete(y))dom.push(h);
      }
      chosen.push({...C,dom:new Set(dom)});
    }
    assert(rem.every(s=>s.size===0),'leftover');
    for(let q=1;q<=6;q++) for(let start=0;start<p;start+=7) {
      const length=7,anchor=mod(stamp*3,p);
      const slots=chosen.map(C=>{
        const i=Array.from({length},(_,j)=>j).find(j=>C.dom.has(mod(start+q*j-anchor,p)));
        if(i===undefined)return {A:C.a*q,B:0};
        const h=mod(start+q*i-anchor,p);
        return {A:C.a*q,B:mod(C.a*h+C.b-C.a*q*i,p)};
      });
      const first=new Set(),last=new Set();
      for(let i=0;i<length;i++){
        const h=mod(start+q*i-anchor,p);
        for(const y of byH[h]){
          const j=chosen.findIndex((C,j)=>C.dom.has(h)&&mod(slots[j].A*i+slots[j].B,p)===y);
          assert(j>=0,'local affine formula');checkedPairs++;
          if(i===0)first.add(j);if(i===length-1)last.add(j);
        }
      }
      if([...first].some(j=>!last.has(j)))switching++;
    }
  }
}
for(let x=1n;x<=300n;x++){
  const z=n=>1n<<BigInt(n);
  const eChart=1062n*((z(28)+z(26))*x+1n)+292n;
  assert(eChart<=z(41)*x,'chart extraction');
  assert((2n*z(28)+z(41))*x<=z(42)*x,'greedy chart count');
  assert(3n*z(28)*x+3n<=z(31)*x,'original agreement');
  assert(z(43)+3n*z(42)+1000n<z(48),'outer scale');
  assert(z(48)+z(44)+3n<z(60),'product scales');
  assert(z(60)+4n<z(62),'minimum parent field');
  highOrder++;
}
console.log(JSON.stringify({checkedPairs,switching,highOrder}));