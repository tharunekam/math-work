"use strict";const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");const get=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p)));const input=get("intervals.json"),prime=get("../first-symbol.json"),map=new Map();for(const x of input){const k=x.origin.join("/");if(!map.has(k))map.set(k,{names:prime[x.ix].row,opts:[]});map.get(k).opts.push({kind:x.kind,j:x.j,[x.kind==="descendant"?"d":"j2"]:x.m,firstK:x.lo,lastK:x.hi});}const want=fs.readdirSync(__dirname).filter(z=>/^word-/.test(z)).sort().flatMap(get);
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


let i=0;for(const v of map.values()){const z=symbolicPairs(v.names,v.opts);assert.deepEqual(z,want[i++]);assert.equal(z.fixedHits.length+z.divisors.length,0);}console.log("Replayed",i,"paired word groups");
