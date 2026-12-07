"use strict";

// Enumerate all primitive positive equal-gap strips with original entries <= H.
// For each, compute every new column having integer Vandermonde invariant.
function enumerate(H) {
  const cube = x => x * x * x;
  function gcd(x,y){ while(y) [x,y]=[y,x%y];return x<0n?-x:x; }
  function root(n,k){
    if(n<0n) throw Error("negative radicand");
    if(n<2n)return n;
    let a=0n,b=1n<<BigInt(Math.ceil(n.toString(2).length/k));
    while(b-a>1n){const c=(a+b)/2n;if(c**BigInt(k)<=n)a=c;else b=c;}
    return b**BigInt(k)===n?b:a;
  }
  const moduli=[13,19,31,37,43,61,67,73,97,109,127,151];
  const residues=moduli.map(p=>{let s=new Set();for(let i=0;i<p;i++)s.add(i*i%p);return s;});
  let strips=[];
  let gaps=new Map;
  for(let a=1;a<H;a++)for(let b=a+1;b<=H;b++){let v=b**3-a**3;if(!gaps.has(v))gaps.set(v,[]);gaps.get(v).push([a,b]);}
  let keys=new Set();
  for(const group of gaps.values()){
    for(let i=0;i<group.length;i++)for(let j=i+1;j<group.length;j++)for(let k=j+1;k<group.length;k++){
      let entries=[...group[i],...group[j],...group[k]];
      if(new Set(entries).size!==6) continue;
      let div=Number(entries.map(BigInt).reduce(gcd));entries=entries.map(e=>e/div);
      if(!keys.has(entries.join())){keys.add(entries.join());strips.push(entries);}
    }
  }
  strips.sort((a,b)=>Math.max(...a)-Math.max(...b)||a.join().localeCompare(b.join()));
  let results=[];
  for(const strip of strips){
    const [u,U,v,V,w,W]=strip;
    const D=BigInt(v**3-u**3), E=BigInt(w**3-u**3), F=E-D, C=4n*D*E*F;
    const Mmax=Math.min(Number((E-1n)/4n),Number(root(C,3)));
    const primes=new Set([2,3]);
    for(let t of [Number(D),Number(E),Number(F)]){
      for(let p=2;p*p<=t;p++){if(t%p===0){primes.add(p);while(t%p===0)t/=p;}}
      if(t>1)primes.add(t);
    }
    let divisors=[1];
    for(const p of primes){for(const d of [...divisors])if(p*d<=Mmax)divisors.push(p*d);}
    const Cmod=moduli.map(p=>Number(C%BigInt(p)));
    let counts={squarefree_sieved_M:0,quadratic_sieve_survivors:0,square_discriminants:0,positive_slope_candidates:0};
    let completions=new Set();
    for(const d of divisors)for(let j=1,m=d;m<=Mmax;j++,m=d*j*j){
      counts.squarefree_sieved_M++;
      if(moduli.some((p,i)=>{const v=m%p;return !residues[i].has(((3*v*((Cmod[i]-(v*v%p)*v)%p))%p+p)%p);}))continue;
      counts.quadratic_sieve_survivors++;
      const M=BigInt(m), disc=3n*M*(C-cube(M));
      const s=root(disc,2);if(s*s!==disc)continue;
      counts.square_discriminants++;
      const A=D*D-D*M+M*M, B=2n*E*D+2n*F*M+M*M;
      for(const num of new Set([B+s,B-s])){
        const den=2n*A, common=gcd(num,den), b=num/common, a=den/common;
        if(b<=a)continue;
        const X=(E-M)*a-(D+M)*b, Y=X+3n*M*a, Z=X+3n*M*b;
        if(X<=0n)continue;counts.positive_slope_candidates++;
        if((cube(Z)-cube(X))*D!==(cube(Y)-cube(X))*E)throw Error("incorrect ratio reconstruction");
        const amount=cube(Y)-cube(X), content=gcd(amount,D);
        const denScale=root(amount/content,3), numScale=root(D/content,3);
        if(cube(denScale)!==amount/content||cube(numScale)!==D/content)continue;
        const n=[X,Y,Z].map(x=>x*numScale), g=n.reduce(gcd,denScale);
        const [x,y,z]=n.map(x=>x/g),q=denScale/g;
        if(cube(y)-cube(x)!==D*cube(q)||cube(z)-cube(x)!==E*cube(q))throw Error("invalid candidate");
        if((y-x)*(z-x)*(z-y)!==M*cube(q))throw Error("invalid invariant");
        const nine=new Set([...strip.map(k=>BigInt(k)*q),x,y,z].map(String));
        completions.add([x,y,z,q,M,nine.size].map(String).join(","));
      }
    }
    results.push({strip,D:String(D),E:String(E),Mmax,counts,completions:[...completions].sort()});
  }
  return {root_height:H,method:"Integer level of product of three differences",results};
}

const H = Number(process.argv[2] || 500);
if (!Number.isInteger(H) || H < 2 || H > 1000) throw Error("Expected root height 2..1000");
console.log(JSON.stringify(enumerate(H), null, 2));
