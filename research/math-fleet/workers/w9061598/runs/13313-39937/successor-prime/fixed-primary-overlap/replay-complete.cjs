"use strict";
const assert = require("node:assert/strict");
const fs = require("node:fs");
const path = require("node:path");
const read = f => JSON.parse(fs.readFileSync(path.join(__dirname, f), "utf8"));
const files = (dir, re) => fs.readdirSync(path.join(__dirname, dir))
  .filter(name => re.test(name)).sort().map(name => read(dir + "/" + name));
const {readRows} = require("../rank-six-prefix36-inputs/decode.cjs");
const prefix34 = readRows().filter(x => x.length === 34);
const direct = files("../rank-six-34-directed", /^range-\d+\.json$/)
  .flatMap(x => x.records).filter(x => x.forms.length)
  .map(x => ({origin:[34,x.i],suffix:[],row:prefix34[x.i],forms:x.forms}));
const level = d => files("../rank-six-shorter/" + d, /^range-\d+\.json$/).flatMap(x => x.rows);
const short = [...level("level2-33"), ...level("level3-32")].filter(x => x.forms?.length);
const earlyBase = level("level2-32").filter(x => x.forms?.length);
assert.equal(earlyBase.length,1);
const options = read("../rank-six-shorter/early-symbolic-size35.json");
const early = options.flatMap(x => x.named.map(y => ({
  origin:x.origin, suffix:[...x.suffix, y.q35], row:[...earlyBase[0].row,y.q35],
  forms:[{j:x.j, firstK:y.firstK, lastK:y.lastK}]
})));
const {symbolicWords} = require("../rank-six-shorter/symbolic/symbolic-words.cjs");
const words = symbolicWords(early.map(x => x.row),
  [{records:early.map((x,i) => ({i,forms:x.forms}))}]);
const {fixedCharacter} = require("./trace.cjs");
const {quarticPeriod} = require("./quartic-period.cjs");
const {towerNorm} = require("./tower.cjs");
const {smoothCompanion} = require("./smooth-companion.cjs");
const ledger = files("traces", /^\d+-\d+\.json$/);
const periods = files("periods", /^\d+-\d+\.json$/);
const towers = files(".", /^tower-\d+-\d+\.json$/);
const pool = [...new Set([...read("../rank-six-34-directed/extended-geometry.json").pool,
  ...read("../rank-six-shorter/short-geometry.json").pool])];
assert.equal(pool.length,589);
function jacobi(a,n){a=(a%n+n)%n;let sign=1;while(a){while(!(a%2n)){a/=2n;if(n%8n===3n||n%8n===5n)sign=-sign}[a,n]=[n,a];if(a%4n===3n&&n%4n===3n)sign=-sign;a%=n;}return n===1n?sign:0}
function ppow(a,e,n){let x=1n;a=(a%n+n)%n;while(e){if(e%2n)x=x*a%n;a=a*a%n;e/=2n}return x}
function mark(rows){const out=[];for(const z of rows){let tips=[31n,223n,607n];for(const v of z.row){const q=BigInt(v);tips=[...tips.filter(t=>(q+1n)%t!==0n),q]}for(const f of z.forms){const j=BigInt(f.j);let ds=new Set([Number((j*13313n-1n)%16n)]);for(const v of tips)for(const x of [...ds])ds.add(x*Number(v%16n)%16);out.push({origin:z.origin,suffix:z.suffix,j:f.j,lowCanSupply:ds.has(1),tips:tips.map(String),reachable:[...ds].sort((a,b)=>a-b)});}}return out}
function geometry(groups,ledger,periods,towerResults,jacobi,ppow){
 const bases=[13313,39937],sources=bases.map(b=>(BigInt(b)**64n+1n)/2n),C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n);
 const gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a}, marks=['10321','13313','39937','1238926361552897','93461639715357977769163558199606896584051237541638188580280321'];
 const cl=new Set(ledger.filter(r=>r.gcd==='1'&&r.exponentBits===92722).map(r=>r.base+'/'+r.discriminant)),pe=new Set(periods.filter(r=>r.gcd==='1'&&r.nonzeroRootGcd==='1'&&r.denominatorGcd==='1'&&r.exponentBits===92722).map(r=>r.base+'/'+r.ell));
 const missing=[new Set(),new Set()],missingPeriod=[new Set(),new Set()],compMissing=[new Set(),new Set()],products=[new Set(),new Set()],cases=[],stats={},excludedMarks=[];
 for(const [i,b] of bases.entries()){if(!cl.has(b+'/13')||!pe.has(b+'/13')||!cl.has(b+'/'+b)||![2,4,8].every(d=>towerResults.some(r=>r.base===b&&r.degree===d&&r.gcd==='1'&&r.denominatorGcd==='1'&&r.exponentBits===92722)))throw Error('missing base/13/dyadic certificates '+b);}
 function eligible(v,i){const ell=BigInt(v),N=sources[i],key=bases[i]+'/'+v,match=jacobi(ell,N)===(ell%4n===1n?1:-1);
   if(!match){if(!cl.has(key)){missing[i].add(v);return true}return false}
   if(ell%4n===1n&&ppow(-N,(ell-1n)/4n,ell)!==1n){if(!pe.has(key)||!cl.has(key)){if(!cl.has(key))missing[i].add(v);if(!pe.has(key))missingPeriod[i].add(v);return true}return false}
   return true;
 }
 for(let i=0;i<2;i++){const allowed=marks.filter(v=>eligible(v,i));if(allowed.length)throw Error('unexcluded repeated mark '+i+' '+allowed);excludedMarks.push(marks);}
 for(const [kind,rows] of Object.entries(groups)){stats[kind]={total:rows.length,assignments:0,forms:0,products:0};for(const[index,row]of rows.entries()){let feasible=false;for(const[i,N]of sources.entries()){
   const j=BigInt(row.j),allowed=row.tips.filter(v=>eligible(v,i)),ds=[1n];for(const d of allowed){const v=BigInt(d),l=ds.length;for(let k=0;k<l;k++)ds.push(ds[k]*v)}
   const valid=ds.filter(D=>(j-1n)*D%1024n===1n&&[1n,3n,9n].includes((2n*(j-1n)*D-1n)%13n));
   if(!valid.length)continue;feasible=true;stats[kind].assignments++;stats[kind].products+=valid.length;
   if(gcd(C,N-1n)!==1n)throw Error('shared residual at -1');const factors=valid.map(d=>({D:String(d),gcd:String(gcd(C,N-(2n*d+1n)))}));if(factors.some(x=>x.gcd!=='1'))throw Error('residual gcd');
   const ts=[1n];for(const v of row.tips){const q=BigInt(v);if(q%4n===3n && cl.has(bases[i]+'/'+v))continue;if(q%4n===3n)compMissing[i].add(v);const n=ts.length;for(let x=0;x<n;x++)ts.push(q*ts[x]);}
   for(const t of ts)products[i].add(String(t));cases.push({kind,index,side:i,origin:row.origin,suffix:row.suffix,j:row.j,tips:row.tips,allowed,products:factors});
 }if(feasible)stats[kind].forms++;}}
 return {stats,cases,earlyCompanionProducts:products.map(s=>[...s]),missing:missing.map(s=>[...s]),missingPeriod:missingPeriod.map(s=>[...s]),compMissing:compMissing.map(s=>[...s]),commonResidualGcdByLayer:sources.map(N=>String(gcd(C,N-1n)))};
}
function quadraticTrace(t, e, modulus){
 let a=0n, b=1n;
 for(const bit of e.toString(2)){
   const aa=(a*a)%modulus, ab=(a*b)%modulus, bb=(b*b)%modulus;
   const c=(t*aa+2n*ab)%modulus,d=(bb-aa)%modulus;
   if(bit==="1"){a=(t*c+d)%modulus;b=-c}else{a=c;b=d}
 }
 return ((t*a+2n*b)%modulus+modulus)%modulus
}

function tracePair(t,e,n) {
  let x=2n,y=t;
  for (const bit of e.toString(2)) {
    const xy=(x*y-t)%n;
    if (bit==="0") { x=(x*x-2n)%n; y=xy; }
    else { x=xy; y=(y*y-2n)%n; }
  }
  return (x+n)%n;
}



const groups = {a:mark(direct), b:mark(short), early:mark(early)};
const layers = [13313,39937];
const g = geometry(groups,ledger,periods,towers,jacobi,ppow);
assert.deepEqual(g.missing,[[],[]]); assert.deepEqual(g.missingPeriod,[[],[]]);
assert.deepEqual(g.compMissing,[[],[]]);
const owner = base => BigInt(base)**64n+1n;
for (const row of ledger) {
  const N = owner(row.base)/2n, u=BigInt(row.residue)-2n;
  let a=N,b=u; while(b) [a,b]=[b,a%b];
  assert.equal(a<0n?-a:a,1n); assert.equal(row.gcd,"1");
}
const result=read("complete.json");
assert.deepEqual(g.stats,result.groups);
assert.deepEqual(g.commonResidualGcdByLayer,result.commonResidualGcdByLayer);
assert.equal(g.cases.length,result.sourceAssignments);
assert.deepEqual(words,result.earlyWords);
assert.deepEqual(options.flatMap(z=>[...z.rBased.map(x=>({j:z.j,kind:"sibling",...x})),
  ...z.descendants.map(x=>({j:z.j,kind:"descendant",...x}))]),result.finalPairOptions);
for(const [i,base] of layers.entries()){
  const is=smoothCompanion(base,g.earlyCompanionProducts[i]);
  assert.deepEqual(is,read("smooth-"+base+".json"));
  assert.equal(is.hits.length,0);
}
if(process.argv.includes("--full")){
  for(const r of ledger) assert.deepEqual(fixedCharacter(r.discriminant,r.base,pool,tracePair,quadraticTrace),r);
  for(const r of periods) for(const mode of ["binary","window"])
    assert.deepEqual(quarticPeriod(r.ell,r.base,pool,mode),r);
  for(const r of towers) for(const mode of ["binary","window"])
    assert.deepEqual(towerNorm(r.base,r.degree,pool,mode),r);
}
console.log(JSON.stringify({groups:g.stats,earlyWords:words.forms,divisionCount:result.divisionCount,
  arithmeticHits:result.hits,remainingPairs:result.finalPairOptions.length},null,2));
