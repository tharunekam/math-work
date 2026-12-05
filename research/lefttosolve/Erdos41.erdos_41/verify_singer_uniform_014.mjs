function restrictedQuartic(maxN=64){
  const abs=x=>x<0n?-x:x;
  const gcd=(x,y)=>y===0n?abs(x):gcd(y,x%y);
  const determinant=(a)=>{
    const n=a.length;if(!n)return 1n;
    let old=1n,sgn=1n;for(let k=0;k<n-1;k++){
      let pivot=k;while(pivot<n&&a[pivot][k]===0n)pivot++;
      if(pivot===n)return 0n;
      if(pivot!==k){[a[pivot],a[k]]=[a[k],a[pivot]];sgn=-sgn;}
      for(let i=k+1;i<n;i++)for(let j=k+1;j<n;j++){
        const val=a[i][j]*a[k][k]-a[i][k]*a[k][j];if(val%old!==0n)throw Error("nonexact Bareiss division");a[i][j]=val/old;
      }
      old=a[k][k];
    }
    return sgn*a[n-1][n-1];
  };
  const resultant=(f,g)=>{
    const n=f.length-1,m=g.length-1;
    if(n<0||m<0){
      const h=n<0?g:f;
      return h.length===1?abs(h[0]):0n;
    }
    if(n===0&&m===0)return gcd(f[0],g[0]);
    const L=n+m,mat=Array.from({length:L},()=>Array(L).fill(0n));
    for(let i=0;i<m;i++)for(let j=0;j<=n;j++)mat[i][i+j]=f[n-j];
    for(let i=0;i<n;i++)for(let j=0;j<=m;j++)mat[i+m][i+j]=g[m-j];
    return abs(determinant(mat));
  };
  const val=Array.from({length:maxN+1},()=>Array.from({length:4},()=>new Map()));
  for(let j=0;j<4;j++)val[j][j].set(0,1n);
  for(let n=4;n<=maxN;n++)for(let h=0;h<4;h++){
    for(const [i,c] of val[n-3][h])val[n][h].set(i+1,c);
    for(const [i,c] of val[n-4][h])val[n][h].set(i,c+(val[n][h].get(i)??0n));
  }
  const normal=(n,h)=>{
    const x=val[n][h];if(!x.size)return [];
    const lo=Math.min(...x.keys()),hi=Math.max(...x.keys()),out=[];
    for(let i=lo;i<=hi;i+=4){if((n-h-3*i)%4!==0 || n-h-3*i<0)throw Error("weight");out.push(x.get(i)??0n);}
    return out;
  };
  const isB3=(ls)=>{const set=new Set();for(let i=0;i<ls.length;i++)for(let j=0;j<=i;j++)for(let k=0;k<=j;k++){const x=ls[i]+ls[j]+ls[k];if(set.has(x))return false;set.add(x);}return true;};
  const polys=Array.from({length:maxN+1},(_,n)=>[normal(n,2),normal(n,3)]);
  const rs=[];for(let r=5;r<=maxN;r++){
    if(!isB3([0,1,4,r]))continue;
    const [f,g]=polys[r],res=resultant(f,g);
    rs.push({r,p2:f.map(String),p3:g.map(String),necessary_prime_divisor:res.toString()});
  }
  return {maxN,rows:rs};
}

function factorEngine(){
  const gcd=(a,b)=>{while(b){[a,b]=[b,a%b]}return a<0n?-a:a;};
  const pow=(a,n,m)=>{let y=1n;a%=m;while(n){if(n&1n)y=y*a%m;a=a*a%m;n>>=1n;}return y;};
  const probable=n=>{
    if(n<2n)return false;
    for(const p of [2n,3n,5n,7n,11n,13n,17n,19n,23n,29n,31n,37n])if(n%p===0n)return n===p;
    let d=n-1n,k=0;while(!(d&1n)){d/=2n;k++}
    for(const a of [2n,325n,9375n,28178n,450775n,9780504n,1795265022n,41n,43n,47n,53n,59n,61n]){
      if(a%n===0n)continue;let y=pow(a,d,n);
      if(y===1n||y===n-1n)continue;
      let ok=false;for(let j=1;j<k;j++){y=y*y%n;if(y===n-1n){ok=true;break}}
      if(!ok)return false;
    }return true;
  };
  const small=[];for(let i=2;i<2000;i++)if(!small.some(p=>p*p<=i&&i%p===0))small.push(i);
  const rho=n=>{for(let c=1n;;c++){
    const next=x=>(x*x+c)%n;let y=2n,r=1n,g=1n,x=0n,ys=0n;
    while(g===1n){
      x=y;for(let i=0n;i<r;i++)y=next(y);
      for(let i=0n;i<r&&g===1n;i+=64n){ys=y;let pr=1n;for(let k=0n;k<64n&&i+k<r;k++){y=next(y);pr=pr*(x>y?x-y:y-x)%n;}g=gcd(pr,n);}
      r*=2n;
    }
    if(g===n){do{ys=next(ys);g=gcd(x>ys?x-ys:ys-x,n)}while(g===1n);}
    if(g!==n)return g;
  }};
  const factors=n=>{const out=[];for(const i of small){let p=BigInt(i);while(n%p===0n){out.push(p);n/=p;}}const visit=x=>{if(x===1n)return;if(probable(x)){out.push(x);return;}const y=rho(x);visit(y);visit(x/y);};visit(n);out.sort((a,b)=>a<b?-1:a>b?1:0);return out;};
  const proofs=new Map();
  function prove(p){
    const name=String(p);if(proofs.has(name))return;
    if(p===2n){proofs.set(name,{p:name,minus_one_factors:[],witness:'1'});return;}
    const fac=factors(p-1n);for(const q of new Set(fac))prove(q);
    if(fac.reduce((a,b)=>a*b,1n)!==p-1n)throw Error('bad factorization');
    for(let a=2n;a<p;a++){
      if(pow(a,p-1n,p)===1n&&[...new Set(fac)].every(q=>gcd(pow(a,(p-1n)/q,p)-1n,p)===1n)){
        proofs.set(name,{p:name,minus_one_factors:fac.map(String),witness:String(a)});return;
      }
    }
    throw Error('primality certificate failed for '+p);
  }
  return {gcd,pow,probable,factors,prove,proofs};
}

function polynomialEngine(p){
  const mod=x=>(x%p+p)%p;
  const ipow=(x,n)=>{let a=1n;for(x=mod(x);n;n>>=1n){if(n&1n)a=a*x%p;x=x*x%p;}return a;};
  const trim=v=>{const a=v.map(mod);while(a.length&&a[a.length-1]===0n)a.pop();return a;};
  const plus=(v,w,sg=1n)=>trim(Array.from({length:Math.max(v.length,w.length)},(_,i)=>(v[i]??0n)+sg*(w[i]??0n)));
  const times=(v,w)=>{const a=Array(v.length+w.length).fill(0n);for(let i=0;i<v.length;i++)for(let j=0;j<w.length;j++)a[i+j]+=v[i]*w[j];return trim(a);};
  const div=(v,w)=>{const den=trim(w);if(!den.length)throw Error('polynomial division by zero');let a=trim(v),q=Array(Math.max(0,a.length-den.length+1)).fill(0n);const inv=ipow(den.at(-1),p-2n);while(a.length>=den.length){const k=a.length-den.length,c=a.at(-1)*inv%p;q[k]=c;for(let j=0;j<den.length;j++)a[j+k]=mod(a[j+k]-c*den[j]);while(a.length&&a.at(-1)===0n)a.pop();}return [trim(q),a];};
  const rem=(v,w)=>div(v,w)[1];
  const monic=v=>{const a=trim(v);return a.length?a.map(x=>x*ipow(a.at(-1),p-2n)%p):[];};
  const gcd=(v,w)=>{v=trim(v);w=trim(w);while(w.length){[v,w]=[w,rem(v,w)];}return monic(v);};
  const pow=(v,n,m)=>{let u=[1n];v=rem(v,m);while(n){if(n&1n)u=rem(times(u,v),m);v=rem(times(v,v),m);n>>=1n;}return u;};
  const X=[0n,1n];
  function factors(input){
    const output=[];let remaining=monic(input);
    if(!remaining.length)throw Error('zero polynomial');
    let seed=314159265n;
    const rng=()=>{seed=(6364136223846793005n*seed+1442695040888963407n)%18446744073709551557n;return seed%p;};
    function split(poly,d){
      if(poly.length===d+1){output.push(monic(poly));return;}
      for(let i=0;i<5000;i++){
        const a=trim(Array.from({length:poly.length-1},rng));
        let z=[];
        if(p===2n){let b=a;for(let k=0;k<d;k++){z=plus(z,b);b=rem(times(b,b),poly);}}
        else z=plus(pow(a,(p**BigInt(d)-1n)/2n,poly),[1n],-1n);
        const g=gcd(z,poly);if(g.length<=1||g.length===poly.length)continue;
        split(g,d);split(div(poly,g)[0],d);return;
      }throw Error('equal-degree split exhausted');
    }
    for(let d=1;remaining.length>1&&d<input.length;d++){
      const z=plus(pow(X,p**BigInt(d),remaining),X,-1n),block=gcd(remaining,z);
      if(block.length<=1)continue;
      const at=output.length;split(block,d);
      for(const f of output.slice(at))while(remaining.length>=f.length&&!rem(remaining,f).length)remaining=div(remaining,f)[0];
    }
    if(remaining.length>1)throw Error('unfactored polynomial');
    for(const f of output){const d=f.length-1;if(rem(plus(pow(X,p**BigInt(d),f),X,-1n),f).length)throw Error('Frobenius end');
      for(let k=1;k<d;k++)if(d%k===0&&gcd(plus(pow(X,p**BigInt(k),f),X,-1n),f).length>1)throw Error('reducible output');}
    return output.sort((x,y)=>x.length-y.length||x.toString().localeCompare(y.toString()));
  }
  return {mod,ipow,trim,plus,times,div,rem,monic,gcd,pow,factors,X};
}

function exceptionalParameters(p,cap,F){
  const z=[0n,1n],periods=[],polys=new Map();
  let h=[[1n],[],[],[]];for(let n=1;n<=cap;n++){
    const x=F.times(z,h[3]);h=[x,F.plus(h[0],x),h[1],h[2]];
    const removeZero=v=>{let i=0;while(i<v.length&&v[i]===0n)i++;return v.slice(i);};
    const g=F.gcd(removeZero(h[2]),removeZero(h[3]));
    if(!g.length){periods.push(n);continue;}
    for(const f of F.factors(g)){const k=f.toString();if(!polys.has(k))polys.set(k,{p:String(p),degree:f.length-1,q:String(p**BigInt(f.length-1)),z_minimal:f.map(String),exponent_sources:[]});polys.get(k).exponent_sources.push(n);}
  }
  return {p:String(p),cap,universal:periods,records:[...polys.values()]};
}

function quarticTower(p,f,polyFactory){
  const F=polyFactory(p),q=p**BigInt(f.length-1),z=F.rem(F.X,f),one=[[1n],[],[],[]],u=[[],[1n],[],[]];
  const add=(x,y,sign=1n)=>F.plus(x,y,sign),mul=(x,y)=>F.rem(F.times(x,y),f);
  const plus=(x,y,sign=1n)=>x.map((c,i)=>add(c,y[i],sign));
  const times=(x,y)=>{const v=Array.from({length:7},()=>[]);for(let i=0;i<4;i++)for(let j=0;j<4;j++)v[i+j]=add(v[i+j],mul(x[i],y[j]));for(let i=6;i>=4;i--){const t=mul(z,v[i]);v[i-3]=add(v[i-3],t);v[i-4]=add(v[i-4],t);}return v.slice(0,4);};
  const power=(x,n)=>{let a=one;while(n){if(n&1n)a=times(a,x);x=times(x,x);n>>=1n;}return a;};
  const eq=(x,y)=>x.every((v,i)=>v.length===y[i].length&&v.every((t,j)=>t===y[i][j]));
  const frob2=power(u,q*q),frob4=power(frob2,q*q);
  const irreducible=eq(frob4,u)&&eq(power(plus(frob2,u,-1n),q**4n-1n),one);
  const step=x=>{const a=mul(z,x[3]);return [a,add(x[0],a),x[1],x[2]];};
  function horizon(target=21){
    const row=[0];let x=one;let period=null;
    for(let i=1;i<=(row.length+1)**3&&row.length<target;i++){
      x=step(x);
      if(!x[1].length&&!x[2].length&&!x[3].length){period=i;break;}
      if(!x[2].length&&!x[3].length)row.push(i);
    }
    return {row,early_period:period};
  }
  return {q,irreducible,power,eq,one,u,horizon};
}

const baseRows=restrictedQuartic(64).rows;
const P=factorEngine(), factorRows=[], free=[], candidates=[], parameters=new Map();
for(const row of baseRows){
  const n=BigInt(row.necessary_prime_divisor), primes=P.factors(n);
  if(primes.reduce((a,b)=>a*b,1n)!==n)throw Error('incomplete factorization');
  for(const p of new Set(primes)){
    P.prove(p);
    const F=polynomialEngine(p),g=F.gcd(row.p2.map(BigInt),row.p3.map(BigInt));
    if(!g.length){free.push({r:row.r,p:String(p)});continue;}
    for(const f of F.factors(g).filter(x=>x[0]!==0n)){
      const elem={p:String(p),degree:f.length-1,q:String(p**BigInt(f.length-1)),z_minimal:f.map(String)};
      candidates.push({r:row.r,...elem});parameters.set(elem.p+':'+f.toString(),elem);
    }
  }
  factorRows.push({r:row.r,prime_factors:primes.map(String)});
}
const exceptional=[exceptionalParameters(2n,216,polynomialEngine(2n)),exceptionalParameters(3n,343,polynomialEngine(3n))];
for(const family of exceptional)for(const rec of family.records)parameters.set(rec.p+':'+rec.z_minimal.toString(),rec);
const towerData=[];
for(const v of parameters.values()){
  const t=quarticTower(BigInt(v.p),v.z_minimal.map(BigInt),polynomialEngine);
  towerData.push({...v,irreducible:t.irreducible,...(t.irreducible?t.horizon():{})});
}
const gq=BigInt;
const beyondFour=towerData.filter(c=>c.irreducible&&gq(c.p)>=5n&&c.row.length>=5);
if(beyondFour.length!==1||beyondFour[0].q!=='13')throw Error('odd candidate mismatch');
const certificates=[];
for(const data of [beyondFour[0],towerData.find(c=>c.q==='131'&&c.irreducible),
  towerData.find(c=>c.q==='8'&&c.row?.length===9),towerData.find(c=>c.q==='9'&&c.row?.length===10)]){
  const q=gq(data.q),tower=quarticTower(gq(data.p),data.z_minimal.map(BigInt),polynomialEngine),v=q**3n+q*q+q+1n;
  const ff=P.factors(v);for(const p of ff)P.prove(p);
  const power=k=>tower.power(tower.u,k).map(c=>c.map(String));
  const pv=power(v);
  if(pv.slice(1).some(c=>c.length))throw Error('norm failed');
  const tests=[...new Set(ff)].map(p=>({prime:String(p),power_residue:power(v/p)}));
  const primitive=tests.every(t=>t.power_residue.slice(1).some(c=>c.length));
  certificates.push({q:String(q),z_minimal:data.z_minimal,v:String(v),projective_order_prime_factors:ff.map(String),power_v:pv,tests,primitive});
}
const maxFor=(pred)=>Math.max(...towerData.filter(x=>x.irreducible&&pred(x)).map(x=>x.row.length));
const totalUpper=[maxFor(c=>c.p==='2'),maxFor(c=>c.p==='3'),4];
if(JSON.stringify(totalUpper)!=='[9,10,4]'||JSON.stringify(certificates.map(c=>c.primitive))!=='[false,true,true,true]')throw Error('extremal certificate');
const result={conventions:'Normalized quartic chart containing exponents [0,1,4]; one-based rank caps i^3.',
  exact_maximum_by_characteristic:{two:9,three:10,at_least_five:4},
  resultant_rows:factorRows,free_fourth_rank_cases:free,nonfree_parameter_occurrences:candidates,
  exceptional_families:exceptional,tower_tests:towerData,order_certificates:certificates,
  primality_certificates:[...P.proofs.values()]};
console.log(JSON.stringify(result,null,2));