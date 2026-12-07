"use strict";
// Lucas proof rows in increasing prime order, with the base prime 2 implicit.
// Each row uses complete factorizations and the two original order conditions.
function generate(targets,hints) {
  const lookup=new Map(hints.map(row=>[BigInt(row.n),row]));
  const nodes=new Map([[2n,{n:2n,w:1n,fs:[]}]]);
  const limit=2097152, sieve=new Uint8Array(limit+1), primes=[];
  for(let p=2;p<=limit;p++) {
    if(sieve[p])continue;
    primes.push(p);
    for(let j=p*p;j<=limit;j+=p)sieve[j]=1;
  }
  function factor(n) {
    if(lookup.has(n))return lookup.get(n).factors.map(BigInt);
    if(n>4398046511104n)throw Error("Missing order factorization "+n);
    let v=Number(n-1n);
    const fs=[];
    for(const p of primes) {
      if(p*p>v)break;
      while(v%p===0){fs.push(BigInt(p));v/=p;}
    }
    if(v>1)fs.push(BigInt(v));
    return fs;
  }
  function power(a,k,n) {
    let r=1n;
    for(a%=n;k;k>>=1n){if(k&1n)r=r*a%n;a=a*a%n;}
    return r;
  }
  function insert(n) {
    if(nodes.has(n))return;
    const m=n-1n, fs=factor(n).sort((a,b)=>a<b?-1:a>b?1:0);
    if(!fs.length||fs.some(p=>p<2n||p>=n)||fs.reduce((a,p)=>a*p,1n)!==m)throw Error("Wrong order factor product "+n);
    const distinct=[...new Set(fs)];
    for(const p of distinct)insert(p);
    const good=a=>power(a,m,n)===1n&&distinct.every(p=>power(a,m/p,n)!==1n);
    let w;
    if(lookup.has(n)) {
      w=BigInt(lookup.get(n).witness);
      if(!good(w))throw Error("Invalid archived Lucas witness "+n);
    } else {
      w=2n;
      while(w<=4096n&&!good(w))w++;
      if(w>4096n)throw Error("No Lucas generator "+n);
    }
    nodes.set(n,{n,w,fs});
  }
  targets.forEach(n=>insert(BigInt(n)));
  return [...nodes.values()].sort((a,b)=>a.n<b.n?-1:a.n>b.n?1:0);
}

function pack(targets,rows) {
  const selected=new Set(targets.map(BigInt)), ids=new Map([[2n,0]]), out=[];
  function put(n) {
    if(!Number.isSafeInteger(n)||n<0)throw Error("Invalid unsigned integer");
    while(n>=128){out.push(128+n%128);n=Math.floor(n/128);}
    out.push(n);
  }
  if(rows[0].n!==2n||selected.has(2n))throw Error("Wrong base");
  for(let i=1;i<rows.length;i++) {
    const {n,w,fs}=rows[i], multiplicity=new Map();
    if(n<=rows[i-1].n)throw Error("Unsorted input");
    put(Number(w-2n)*2+Number(selected.has(n)));
    for(const p of fs)multiplicity.set(p,(multiplicity.get(p)||0)+1);
    put(multiplicity.get(2n)-1);
    multiplicity.delete(2n);
    put(multiplicity.size);
    let prev=0;
    for(const [p,e] of multiplicity) {
      const j=ids.get(p);
      if(j===undefined||j<=prev)throw Error("Invalid factor backlink");
      put((j-prev-1)*2+Number(e>1));
      if(e>1)put(e-2);
      prev=j;
    }
    ids.set(n,i);
  }
  return Uint8Array.from(out);
}

function verify(bytes) {
  const rows=[{n:2n,w:1n,fs:[]}],targets=[];
  let cursor=0,full=0,proper=0,multiplicity=0;
  function read() {
    let n=0,power=1;
    for(let i=0;i<8;i++) {
      if(cursor===bytes.length)throw Error("Truncated record");
      const b=bytes[cursor++];
      n+=(b%128)*power;
      if(b<128&&Number.isSafeInteger(n))return n;
      power*=128;
    }
    throw Error("Overlong record");
  }
  function exp(a,k,m) {
    let value=1n;
    while(k>0n){if(k%2n===1n)value=value*a%m;k/=2n;a=a*a%m;}
    return value;
  }
  while(cursor<bytes.length) {
    const flags=read(), w=2n+BigInt(Math.floor(flags/2));
    const fs=Array(read()+1).fill(2n);
    const odd=read();
    let ix=0;
    for(let j=0;j<odd;j++) {
      const word=read();
      ix+=1+Math.floor(word/2);
      if(ix>=rows.length)throw Error("Forward factor index");
      const e=word%2?2+read():1;
      for(let k=0;k<e;k++)fs.push(rows[ix].n);
    }
    const m=fs.reduce((a,p)=>a*p,1n), n=m+1n;
    if(n<=rows[rows.length-1].n||m>=256n**16n||exp(w,m,n)!==1n)throw Error("Incorrect full Lucas order "+n);
    for(const p of new Set(fs)) {
      if(exp(w,m/p,n)===1n)throw Error("Incorrect proper Lucas order "+n);
      proper++;
    }
    full++;multiplicity+=fs.length;
    rows.push({n,w,fs});
    if(flags%2)targets.push(String(n));
  }
  return {rows,targets,full,proper,multiplicity};
}
module.exports={generate,pack,verify};

if(require.main===module) {
  const fs=require("node:fs"),path=require("node:path"),crypto=require("node:crypto");
  const [mode,argument]=process.argv.slice(2);
  const sha=data=>crypto.createHash("sha256").update(data).digest("hex");
  const expected="c9fc755f42c0ba7cc644c2c4c480f2e2e51c0e2f1cf5f3eb5c6216ac121abac8";
  const json=p=>JSON.parse(fs.readFileSync(p,"utf8"));
  let bytes;
  if(mode==="--verify")bytes=Buffer.from(fs.readFileSync(argument,"ascii").trim(),"base64");
  else {
    if(mode!=="--generate"||!argument)throw Error("Use --generate <new-output.b64> or --verify <existing.b64>");
    const top=path.resolve(__dirname,"../../..");
    const targets=json(path.join(__dirname,"targets.json"));
    if(sha(JSON.stringify(targets)+"\n")!=="f21d16e50a40978a7e62c4f992b87e7d2345ad81a1b05a47a452cbbbc066623f")throw Error("Wrong target inventory");
    const hints=json(path.join(top,"lucas-90.json")).concat(json(path.join(top,"optimal-width/outer-certificate.json")).newLucas,
      json(path.join(top,"optimal-width/support/verification/predecessor-lucas.json")));
    bytes=pack(targets,generate(targets,hints));
    if(sha(bytes)!==expected)throw Error("Regenerated packet differs");
    fs.writeFileSync(argument,Buffer.from(bytes).toString("base64")+"\n",{flag:"wx"});
  }
  if(sha(bytes)!==expected||bytes.length!==175369)throw Error("Pack digest mismatch");
  const r=verify(bytes);
  if(r.rows.length!==22820||r.targets.length!==9770||r.full!==22819||r.proper!==93705||r.multiplicity!==123351)
    throw Error("Incomplete Lucas verification");
  console.log(JSON.stringify({sha256:sha(bytes),recursivePrimes:r.rows.length,targets:r.targets.length,full:r.full,proper:r.proper,
    factorOccurrences:r.multiplicity,maximum:String(r.rows[r.rows.length-1].n)}));
}
