const fs=require('node:fs');
const path=require('node:path');
const base=__dirname;
const l=JSON.parse(fs.readFileSync(path.join(base,'kernel-layout.json'),'utf8'));
const lean=fs.readFileSync(path.join(base,l.summary.target),'utf8');
function auditShape(lean,ledger) {
 const prefixes=new Map(),names=new Map(),used=new Set(),blocks=new Set(),joins={ranges:0,exponentFamilies:0,individualExponents:0,size:0,primitive:0};
 const B=10n**21n;const ck=(ok,msg)=>{if(!ok)throw Error(msg)};const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const prefixPattern=/^private abbrev (prefix\d+) : Coordinates := \[((?:\(\d+, \d+\)(?:, )?)+)\]$/gm;
 for(const m of lean.matchAll(prefixPattern))prefixes.set(m[1],[...m[2].matchAll(/\((\d+), (\d+)\)/g)].map(x=>[+x[1],+x[2]]));
 const entry=lean.indexOf('private theorem case');const exit=lean.indexOf('end OddWeirdSubproblems',entry);
 const defs=lean.slice(entry,exit).trim().split(/\n\n+/);
 const formula=v=>v==='B'?B:BigInt(v);
 const expect=(actual,want,origin)=>ck(equal(actual,want),origin+' '+JSON.stringify({actual,want}));
 const id=(s)=>{ck(names.has(s),s);used.add(s);return names.get(s)};
 const key=(fs,r,lo,hi)=>JSON.stringify([fs,r,lo,hi]);const entries=new Map(ledger.rows.map(o=>[key(o.fs,o.r,o.p,o.z),o]));
 function sumNum(fs){let u=1n,s=1n;for(const [p,e] of fs){const x=BigInt(p);u*=x**BigInt(e);s*=(x**BigInt(e+1)-1n)/(x-1n)}return [u,s]}
 const natural=s=>s==='B'?'B':Number(s);
 for(let d of defs){d=d.replace(/\(10 \^ 21\)/g,'B');const m=d.match(/^(?:private )?theorem (case\d+|tenPrimeValuationOne) : CaseRange (prefix\d+) (\d+) (\d+|B) (\d+) :=\n  ([\s\S]*)$/);ck(m,d.slice(0,180));const [,name,f,p,z,r,proof]=m,fs=prefixes.get(f),lo=+p,hi=natural(z),count=+r;
 if(proof.startsWith('checkedRange')){const k=key(fs,count,lo,hi);ck(entries.has(k)&&!blocks.has(k),'missing/duplicate '+k);blocks.add(k)}
 else if(proof.startsWith('rangeClosed_of_nodeClosed')){const [u,s]=sumNum(fs);ck(count>0&&s>=2n*u,'nondeficient '+name);joins.primitive++}
 else if(proof.startsWith('rangeClosed_append')){const ids=[...proof.matchAll(/\bcase\d+/g)].map(x=>id(x[0]));let next=lo;for(const [f2,r2,p2,z2] of ids){expect([f2,r2,p2],[fs,count,next],name);next=z2}expect(next,hi,name);joins.ranges+=ids.length-1}
 else if(proof.startsWith('onePrime')){const w=proof.match(/^onePrime (prefix\d+) (\d+) (\d+) \(by decide\)/);ck(w&&w[1]===f&&+w[2]===lo&&+w[3]===count-1&&lo%2===1&&hi===lo+2,name+' onePrime');let e=1;
 const event=/nextExponent (prefix\d+) (\d+) (\d+) (\d+) (\d+) \(nodeClosed_of_block \(r := (\d+)\) (case\d+)\)/g;
 const tails=[...proof.matchAll(event)];ck(tails.length===(proof.match(/nextExponent/g)||[]).length,name+' lost family');
 for(const b of tails){expect([b[1],+b[2],+b[3],+b[4],+b[5],+b[6]],[f,lo,e,lo+2,count-1,count-2],name);expect(id(b[7]),[[...fs,[lo,e]],count-1,lo+2,'B'],name);e++;joins.individualExponents++}
 const last=proof.match(/finalExponent (prefix\d+) (\d+) (\d+) (\d+) (\d+) \(by decide\) \(by decide \+kernel\)/);ck(last,name);
 expect([last[1],+last[2],+last[3],+last[4],+last[5]],[f,lo,e,lo+2,count-1],name);
 const [u]=sumNum(fs);let minimal=u*BigInt(lo)**BigInt(e);for(let k=0;k<count-1;k++)minimal*=BigInt(lo+2+2*k);ck(minimal>=B,'size '+name);joins.size++;joins.exponentFamilies++}
 else throw Error('unknown '+proof);
 names.set(name,[fs,count,lo,hi]);}
 expect(id('tenPrimeValuationOne'),[[[3,1]],9,5,'B'],'root');ck(names.size===used.size,'unused proof');ck(blocks.size===entries.size,'unused arithmetic blocks');
 return {prefixes:prefixes.size,lemmas:names.size,blocks:blocks.size,joins,terminal:'v3=1, nine remaining primes, 5 <= next < 10^21'};
}
console.log(JSON.stringify(auditShape(lean,l)));
