function verifyLiteralRows(source) {
  function array(name) {
    const pattern = new RegExp('(?:private def|let) '+name+' : Array ℕ := #\\[([\\s\\S]*?)\\]');
    const match = source.match(pattern);
    if (!match) throw Error('Missing exact array '+name);
    return match[1].split(',').map(s=>BigInt(s.trim()));
  }
  const atoms = array('atoms'), divisors = array('divisors'), records = array('records');
  const stats = {rows:0, terminal:0, priced:0, child_references:0, real_qualified_edges:0, divisor_excluded_edges:0, exact_prices:0, price_by_cost:0, price_by_divisor:0, special_congruences:0, mersenne:0, subsets:0};
  const rows = [], used = new Set();
  const max=(a,b)=>a>b?a:b, min=(a,b)=>a<b?a:b;
  const sorted=xs=>[...xs].sort((a,b)=>a<b?-1:a>b?1:0);
  const signature=(b,D,xs)=>[b,D,...sorted(xs)].join('/');
  for (let i=0; i<records.length; i++) {
    let suffix=records[i];
    const verify=(test,msg)=>{if(!test)throw Error('Row '+i+' '+msg);};
    function read(){
      let value=0n;
      for(let k=0;k<32;k++){const byte=suffix%256n; suffix/=256n; value+=(byte%128n)<<(7n*BigInt(k));if(byte<128n)return value;}
      throw Error('Exceeded 32-byte varint');
    }
    const readMany=(len)=>Array.from({length:Number(len)},()=>read());
    const level=read(), power=read(), D=1n<<power, n=read();
    verify(n<=25n,'factor list width');
    const xs=readMany(n).map(k=>atoms[Number(k)]);
    verify(xs.every(x=>x>1n)&&new Set(xs).size===xs.length,'distinct factor support');
    const z=read(),H=read(),e=read(),M=1n<<read();
    const floor=H>1n?(2n*M+H-2n)/(H-1n):0n;
    const costs=readMany(n).map(d=>d+floor);
    const ds=readMany(read()).map(k=>divisors[Number(k)]);
    const kids=readMany(read()).map(Number);
    verify(suffix===0n&&level>0n,'decode exhaustion / positive level');
    verify(ds.every(d=>d>1n),'divisor dictionary bounds');
    const b=xs.reduce(max,0n), B=6n*xs.reduce((a,b)=>a*b,1n);
    const row={i,level,b,D,xs,kids};
    rows.push(row);stats.rows++;
    const successors=new Set(), reached=new Set();
    for (const kid of kids) {
      verify(Number.isSafeInteger(kid)&&kid>=0&&kid<i&&rows[kid].level+1n===level,'child schedule');
      const r=rows[kid];successors.add(signature(r.b,r.D,r.xs));used.add(kid);stats.child_references++;
    }
    if (z===0n) { verify(B<=D,'terminal threshold');stats.terminal++;continue; }
    stats.priced++;
    verify(e>=2n&&H>=2n&&D<=B,'priced row parameters');
    verify(floor*(H-1n)>=2n*M&&costs.every(c=>c*(H-1n)>=2n*M),'rate and cost floors');
    const T=max(2097153n,min(H,6n*z-1n)),V=3n*((1n<<e)-2n),W=1n<<100n,A=costs.reduce((a,b)=>a+b,0n);
    verify(B*(V*M*W+8n*T*M*W+A*T*V*W+T*V*M)<(B-D)*T*V*M*W,'strict rational budget');
    const excluded=q=>q===23n||q===137n||q===547n;
    const composite=q=>ds.some(d=>d>1n&&d<q&&q%d===0n);
    for(let k=0n;k<e;k++){const q=(1n<<k)-1n;verify(q<z||excluded(q)||composite(q),'Mersenne '+q);stats.mersenne++;}
    for(let mask=0;mask<2**xs.length;mask++){
      let u=1n,cost=0n;const retained=[];
      for(let f=0;f<xs.length;f++)if(mask&(1<<f)){u*=xs[f];cost+=costs[f];}else retained.push(xs[f]);
      stats.subsets++;
      const special=6n*u-1n;
      if(special>=min(b+1n,z)&&special<=max(z-1n,H)){verify(special%2097152n!==1n,'special congruence '+special);stats.special_congruences++;}
      const upper=max(H,z-1n);
      for(let factor=2n,q=2n*u-1n; q<=upper;factor*=2n,q=2n*q+1n){
        if(mask&&z<=q&&q<=H){
          stats.exact_prices++;
          if ((q-1n)*cost>=2n*M) stats.price_by_cost++;
          else {verify(composite(q),'unpaid price '+q);stats.price_by_divisor++;}
        }
        if(b<q&&q<z&&!excluded(q)){
          const key=signature(q,D*factor,[q,...retained]);
          if(successors.has(key)){reached.add(key);stats.real_qualified_edges++;}
          else {verify(composite(q),'missing child '+q);stats.divisor_excluded_edges++;}
        }
      }
    }
    verify(reached.size===successors.size,'unreached listed successor');
  }
  return {stats,unreferenced:rows.filter(r=>!used.has(r.i)).map(r=>({i:r.i,l:String(r.level),b:String(r.b),D:String(r.D),xs:r.xs.map(String)}))};
}

const {readFileSync} = require('node:fs');
const source = readFileSync(0, 'utf8');
process.stdout.write(JSON.stringify(verifyLiteralRows(source), null, 2) + '\n');
