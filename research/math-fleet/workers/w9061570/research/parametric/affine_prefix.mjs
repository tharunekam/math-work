export function quadraticOffset(prefix, code, onRoute) {
  const P = BigInt(prefix), C = BigInt(code);
  if (P <= 100n*C || P > 10000n*(C+1n)) return null;
  let offsets=0, nonnegative=0, candidates=0;
  for(let k=0,H=1n;H<(4n*P*C)**2n;k++,H*=10n){
    offsets++;
    const D=(H*(P+100n))**2n-4n*H*P*P*C;
    if(D<0n) continue;
    nonnegative++;
    if(!squareResidues[Number(D%15015n)])continue;
    candidates++;
    const q=isqrt(D);if(q*q===D)onRoute({P:String(P),C:String(C),k,root:String(q)});
  }
  return {offsets,nonnegative,candidates};
}
const squareResidues=new Uint8Array(15015);
for(let i=0;i<15015;i++)squareResidues[i*i%15015]=1;
function isqrt(n) {
  if(n<2n)return n;
  let r=1n<<BigInt(Math.ceil(n.toString(2).length/2));
  for(;;){const s=(r+n/r)>>1n;if(s>=r)return r;r=s;}
}
function aggregate() {
  return {inspected:0,admissible_prefixes:0,digit_offsets:0,
    nonnegative_discriminants:0,possible_square_residues:0,routes:[]};
}
function add(result,p,c) {
  result.inspected++;
  const counts=quadraticOffset(p,c,x=>result.routes.push(x));
  if(!counts)return;
  result.admissible_prefixes++;result.digit_offsets+=counts.offsets;
  result.nonnegative_discriminants+=counts.nonnegative;
  result.possible_square_residues+=counts.candidates;
}

export function allSinglePowerPrefixes() {
  const result=aggregate(),limit=220000,mark=new Uint8Array(limit+1);
  for(let p=2;p<=limit;p++){
    if(mark[p])continue;
    if(p*p<=limit)for(let j=p*p;j<=limit;j+=p)mark[j]=1;
    if(p===2||p===5)continue;
    const b=BigInt(p);
    for(let a=2,P=b*b;P/b<=110000n*BigInt(a);a++,P*=b)
      add(result,P,BigInt(String(p)+String(a)));
  }
  return result;
}

export function boundedGeneralPrefixes(limit) {
  if(!Number.isSafeInteger(limit)||limit<3||limit>100000000)throw Error("invalid cofactor bound");
  const result=aggregate(),spf=new Uint16Array(Math.floor(limit/2)+1);
  for(let p=3;p*p<=limit;p+=2)if(!spf[p>>1])
    for(let j=p*p;j<=limit;j+=2*p)if(!spf[j>>1])spf[j>>1]=p;
  for(let f=3;f<=limit;f+=2){
    if(f%5===0)continue;
    let v=f,t="";
    while(v>1){const p=spf[v>>1]||v;let a=0;
      do{a++;v/=p;}while(v%p===0);
      t+=String(p)+String(a);
    }
    add(result,BigInt(f),BigInt(t));
  }
  return result;
}
