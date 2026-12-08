"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict"),read=f=>JSON.parse(fs.readFileSync(path.join(__dirname,f),"utf8"));
const {easyFixedGeometry,easyFixedArithmetic,tracePair,quadraticTrace}=require("../fixed/replay.cjs"),rows=require("../words.cjs").reconstruct().filter(z=>z.names.length===16),options=read("choices.json");
function symbolicPairs(known,options) {
 const C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),M=1n<<64n,mask=M-1n;
 const orbit=[1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],words=new Set();
 for(const [i,b] of orbit.entries()){let y=b%(4n*M);const seen=new Set();for(let n=0;!seen.has(y);n++){seen.add(y);if(n>=[3,9,9][i])words.add((M-(y+3n)/4n)&mask);y=y*y%(4n*M)}if(y!==1n)throw Error('nonterminal orbit');}
 const nu = n=>{if(n===0n)throw Error('zero');let t=0;for(;n%2n===0n;n/=2n)t++;return t;};
 const inv = a=>{let x=1n;for(let i=0;i<6;i++)x=x*(2n-a*x)&mask;if((a*x&mask)!==1n)throw Error('nonunit');return x;};
 let tips=[31n,223n,607n];for(const ref of known){const t=BigInt(ref);tips=[...tips.filter(x=>(t+1n)%x!==0n),t];}
 const sum=[3n,5n,7n,19n,31n,223n,607n,...known.map(BigInt)].reduce((s,p)=>s+nu(p+1n),0);
 const products=[1n],inverses=[1n];for(const p of tips){const len=products.length,h=inv(p);for(let i=0;i<len;i++){products.push(products[i]*p&mask);inverses.push(inverses[i]*h&mask);}}
 const result={tips:tips.map(String),wordCount:words.size,fixedSubsets:products.length,fixedHits:[],rows:[],divisors:[]};
 for(const [i,p]of products.entries())if(words.has(p))result.fixedHits.push({subset:i,residue:String(p)});
 for(const row of options){const j=BigInt(row.j),d=row.kind==='descendant'?BigInt(row.d):1n;
  const A=j*13313n-1n,B=j*39936n,E=row.kind==='sibling'?BigInt(row.j2)*13313n-1n:d*A-1n,F=row.kind==='sibling'?BigInt(row.j2)*39936n:d*B;
  const first=BigInt(row.firstK),last=BigInt(row.lastK),cap=sum+nu(j)+nu(row.kind==='sibling'?BigInt(row.j2):d)+5+9+2*63+438+490+1508;
  const out={...row,cap,forms:[]};
  for(const [u,v]of [[1,0],[0,1],[1,1]]){const a=u&&v?A*E:u?A:E,b=u&&v?A*F+B*E:u?B:F,c=u&&v?B*F:0n;
   const t=nu(b),div=1n<<BigInt(t),period=M/div,small=div-1n;
   if(c%(2n*div)!==0n||last-first>=period)throw Error('missing simple Hensel/root-interval argument');
   const b1=b/div,c1=c/div,bInv=inv(b1),buckets=new Map();
   for(const w of words){const key=Number(w&small);if(!buckets.has(key))buckets.set(key,[]);buckets.get(key).push(w)}
   const counts={u,v,valuation:t,period:String(period),products:products.length,wordCongruences:0,exactDivisions:0};
   for(let i=0;i<products.length;i++){const bucket=buckets.get(Number(products[i]*a&small));if(!bucket)continue;
    for(const w of bucket){counts.wordCongruences++;const target=(inverses[i]*w-a)&mask;if(target%div)throw Error('bucket mismatch');
     const e=target/div;let k=e*bInv&(period-1n);
     if(c1)for(let h=0;h<64-t;h++){const bit=1n<<BigInt(h);if((c1*k*k+b1*k-e)&bit)k^=bit;}
     if(((a+b*k+c*k*k)*products[i]&mask)!==w)throw Error('bad root');
     if(k<first)k+=((first-k+period-1n)/period)*period;if(k>last)continue;counts.exactDivisions++;
     const r=13313n+39936n*k,q=j*r-1n,Q=E+F*k;if(C%r===0n)result.divisors.push({row:out.kind,j:out.j,k:String(k),r:String(r),q:String(q),Q:String(Q),u,v,subset:i,word:String(w)});
    }
   }out.forms.push(counts);
  }result.rows.push(out);
 }return result;
}

function descendantFixedGeometry(rows,options,geometry){const left=new Set(),right=new Set(),pool=new Set();let total=0;for(const d of [...new Set(options.flatMap(z=>z.descendants.map(s=>s.d)))]){const use=[];for(const [i,v] of rows.entries()){const forms=options.filter(z=>z.i===i&&z.descendants.some(s=>s.d===d)).map(z=>({j:String(BigInt(d)*(BigInt(z.j)-1n)),ranges:[[z.lo,z.hi]]}));if(forms.length)use.push({names:v.names,forms})}const g=geometry(use);for(const t of g.left)left.add(String((BigInt(d)+1n)*BigInt(t)));for(const t of g.right)right.add(t);for(const t of g.tips)pool.add(t);total+=g.subsets}const sort=s=>[...s].sort((a,b)=>BigInt(a)<BigInt(b)?-1:1);return {subsets:total,left:sort(left),right:sort(right),tips:sort(pool)}}
function pairVariableSeparation(rows,secondLimit){const qmax=rows.reduce((M,x)=>BigInt(x.cut)-1n>M?BigInt(x.cut)-1n:M,0n)*secondLimit,pool=[...new Set(['3','5','7','19','31','223','607',...rows.flatMap(x=>x.names)])],D=pool.reduce((p,q)=>p*BigInt(q),1n),bits=x=>x.toString(2).length,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},out=[];for(const [i,b] of [1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n].entries()){const v=[];for(let k=[3,9][i];;k++){const t=(b**(2n**BigInt(k))+3n)/4n;if(t>D*qmax){v.push({k,largerThanProduct:true,bits:bits(t)});break}const h=gcd(t,D);v.push({k,gcd:String(h),cofactorBits:bits(t/h),greaterThanSymbolic:t/h>qmax});}out.push({base:String(b),sequence:v})}return {poolCount:pool.length,poolBits:bits(D),qmax:String(qmax),sequences:out}}
const g=descendantFixedGeometry(rows,options,easyFixedGeometry),choices=read("../fixed/choices.json"),pool=new Set([...choices.pool,...read("single-rows.json").flatMap(z=>easyFixedGeometry([z]).tips)]);assert.equal(pool.size,209);assert.ok(g.tips.every(q=>pool.has(q)));const ds=read("pair-dyadic.json");
for(const [i,row]of rows.entries()){const opts=options.filter(x=>x.i===i).flatMap(z=>[...z.descendants.map(v=>({kind:"descendant",j:z.j,d:v.d,firstK:v.lo,lastK:v.hi})),...z.siblings.map(v=>({kind:"sibling",j:z.j,j2:v.j2,firstK:v.lo,lastK:v.hi}))]);assert.deepEqual(symbolicPairs(row.names,opts),ds[i]);}
assert.ok(ds.every(z=>!z.fixedHits.length&&!z.divisors.length));assert.equal(Math.max(...ds.flatMap(z=>z.rows.map(x=>x.cap))),2830);
const maxSecond=options.reduce((a,z)=>a>BigInt(z.cut)?a:BigInt(z.cut),0n);assert.deepEqual(pairVariableSeparation(rows,maxSecond),read("pair-variable.json"));
for(const x of [13313,39937]){const a=easyFixedArithmetic(x,g,choices.companion);assert.deepEqual(a,read("descendant-companion-"+x+".json"));assert.equal(a.commonCAtTip,"1");assert.equal(a.commonCAtOne,"1");assert.deepEqual(a.divisorHits,[]);}
const source=read("../../../rank-six-shorter/short-geometry.json").pool,added=[...new Set(rows.flatMap(z=>z.names))].filter(x=>!source.includes(x)),ratio=added.reduce((a,x)=>a*BigInt(x),1n),C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};assert.equal(added.length,3);const crt=read("pair-crt-lifts.json"),prior=read("../../../rank-six-shorter/symbolic/crt-inputs.json"),primes=[...prior.firstWheel,...prior.secondWheel,...prior.otherGroups.flat()].sort((a,b)=>a-b);assert.deepEqual(crt.map(x=>x.d),primes);
for(const row of crt){const base=read("../../../rank-six-shorter/paired/characters/character-"+row.d+".json"),r=BigInt(base.residue),v=tracePair(r,ratio,C);assert.equal(base.exponentBits,1137390);assert.equal(row.previous,base.residue);assert.equal(row.ratio,String(ratio));assert.equal(v,quadraticTrace(r,ratio,C));assert.equal(String(v),row.residue);assert.equal(gcd(C,v-2n),1n);}
const cover=read("../../../rank-six-34-directed/symbolic/crt-complete.json");for(const z of options){assert.ok(BigInt(z.lo)>=BigInt(cover.lowK));assert.ok(BigInt(z.hi)<=BigInt(cover.highK));}
console.log(options.reduce((a,z)=>a+z.descendants.length,0),"closed descendants;",options.reduce((a,z)=>a+z.siblings.length,0),"sibling intervals");
