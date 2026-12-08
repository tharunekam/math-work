"use strict";
const fs=require("node:fs"),path=require("node:path"),assert=require("node:assert/strict");
const read=p=>JSON.parse(fs.readFileSync(path.join(__dirname,p),"utf8")),rows=require("../words.cjs").reconstruct().filter(x=>x.names.length===17);
const {fixedCharacter}=require("../../../fixed-primary-overlap/trace.cjs"),{quarticPeriod}=require("../../../fixed-primary-overlap/quartic-period.cjs");
function easyFixedGeometry(rows){const named=new Set(),left=new Set(),right=new Set();let subsets=0;for(const row of rows){let t=[31n,223n,607n];for(const s of row.names){const q=BigInt(s);t=[...t.filter(v=>(q+1n)%v!==0n),q]}for(const q of t)named.add(String(q));const ds=[1n];for(const q of t){const n=ds.length;for(let k=0;k<n;k++)ds.push(ds[k]*q)}subsets+=ds.length;const jSet=new Set(row.forms.filter(f=>f.ranges.length).map(f=>Number(BigInt(f.j)%64n)));for(const D of ds){const rem=Number(D%64n);if(rem===1)right.add(String(D));if([...jSet].some(j=>((j+63)*rem)%64===1))left.add(String(D))}}const byNum=(a,b)=>BigInt(a)<BigInt(b)?-1:BigInt(b)<BigInt(a)?1:0;return {rows:rows.length,subsets,tips:[...named].sort(byNum),left:[...left].sort(byNum),right:[...right].sort(byNum)}}
function easyFixedArithmetic(base,geometry,characters){const s=BigInt(base),N=(s**64n+1n)/2n,C=(2n**3328n+1n)/((2n**256n+1n)*13313n*39937n),cap=(N/(1n<<57n)+1n)/2n,marks=[13313n,39937n,1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n],gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};const companion=geometry.right.filter(t=>!characters.some(q=>BigInt(t)%BigInt(q)===0n)),U=[];for(let p=1n;p<=cap;p*=marks[3])for(let f=p;f<=cap;f*=marks[2])for(let v=f;v<=cap;v*=marks[1])for(let u=v;u<=cap;u*=marks[0])U.push(u);U.sort((a,b)=>a<b?-1:a>b?1:0);let count=0,residueProduct=1n;const residualHits=[],divisorHits=[],counts=[];for(const t of geometry.left){const d=BigInt(t),v=N-(2n*d+1n);residueProduct=residueProduct*(v%C)%C;}const jointGcd=gcd(C,residueProduct);if(jointGcd!==1n)for(const t of geometry.left){const k=gcd(C,N-(2n*BigInt(t)+1n));if(k!==1n)residualHits.push({D:t,gcd:String(k)})}for(const t of companion){let n=0;const d=BigInt(t),bound=cap/d;for(const u of U){if(u>bound)break;const H=d*u;if(H<=1n)continue;const p=2n*H-1n;n++;if(N%p===0n)divisorHits.push({D:t,H:String(H),p:String(p)})}counts.push({tip:t,divisions:n});count+=n}return {base,leftProducts:geometry.left.length,companionProducts:companion.length,cofactorSmoothTerms:U.length,commonCAtOne:String(gcd(C,N-1n)),leftProductResidue:String((residueProduct+C)%C),commonCAtTip:String(jointGcd),residualHits,directDivisions:count,counts,divisorHits}}
function variableSeparation(rows){const qmax=rows.reduce((M,x)=>BigInt(x.cut)-1n>M?BigInt(x.cut)-1n:M,0n),pool=[...new Set(['3','5','7','19','31','223','607',...rows.flatMap(x=>x.names)])],D=pool.reduce((p,q)=>p*BigInt(q),1n),bits=x=>x.toString(2).length,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a},out=[];for(const [i,b] of [1238926361552897n,93461639715357977769163558199606896584051237541638188580280321n].entries()){const v=[];for(let k=[3,9][i];;k++){const t=(b**(2n**BigInt(k))+3n)/4n;if(t>D*qmax){v.push({k,largerThanProduct:true,bits:bits(t)});break}const h=gcd(t,D);v.push({k,gcd:String(h),cofactorBits:bits(t/h),greaterThanSymbolic:t/h>qmax});}out.push({base:String(b),sequence:v})}return {poolCount:pool.length,poolBits:bits(D),qmax:String(qmax),sequences:out}}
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




function jacobi(a,n){a=(a%n+n)%n;let sign=1;while(a){while(!(a%2n)){a/=2n;if(n%8n===3n||n%8n===5n)sign=-sign}[a,n]=[n,a];if(a%4n===3n&&n%4n===3n)sign=-sign;a%=n;}return n===1n?sign:0}
function ppow(a,e,n){let x=1n;a=(a%n+n)%n;while(e){if(e%2n)x=x*a%n;a=a*a%n;e/=2n}return x}

const geometry=easyFixedGeometry(rows),qs=read("choices.json"),q=read("quadratic.json"),periods=read("quartics.json"),marks=["13313","39937","1238926361552897","93461639715357977769163558199606896584051237541638188580280321"];
assert.equal(geometry.tips.length,187);assert.equal(geometry.left.length,22051);assert.equal(geometry.right.length,26125);
assert.deepEqual(variableSeparation(rows),read("variable.json"));assert.deepEqual(geometry.tips,qs.pool);assert.ok(qs.companion.every(d=>BigInt(d)%4n===3n));
const pool794=new Set([...read("../../../rank-five-19-regular/complete.json").pool,...read("../../late-18/expanded-pool.json").added]);assert.equal(pool794.size,794);assert.ok(rows.every(r=>r.names.every(x=>pool794.has(x))));
for(const base of [13313,39937]){const N=(BigInt(base)**64n+1n)/2n,gcd=(a,b)=>{while(b)[a,b]=[b,a%b];return a<0n?-a:a};for(const d of [...qs.companion,...marks]){
 const row=q.find(x=>x.base===base&&x.discriminant===d);assert.ok(row);assert.equal(row.gcd,"1");assert.equal(gcd(N,BigInt(row.residue)-2n),1n);
 if(process.argv.includes("--full"))assert.deepEqual(fixedCharacter(d,base,geometry.tips,tracePair,quadraticTrace),row);
 }
 for(const m of marks){const d=BigInt(m);if(jacobi(d,N)===-1)continue;const e=periods.find(x=>x.base===base&&x.ell===m);assert.ok(e);assert.equal(e.gcd,"1");assert.equal(e.nonzeroRootGcd,"1");assert.equal(e.denominatorGcd,"1");assert.equal(gcd(N,BigInt(e.resultant)),1n);assert.notEqual(ppow(-N,(d-1n)/4n,d),1n);
 if(process.argv.includes("--full"))for(const method of ["binary","window"])assert.deepEqual(quarticPeriod(m,base,geometry.tips,method),e);
 }
 const out=easyFixedArithmetic(base,geometry,qs.companion);assert.deepEqual(out,read("companion-"+base+".json"));assert.equal(out.commonCAtOne,"1");assert.equal(out.commonCAtTip,"1");assert.deepEqual(out.residualHits,[]);assert.deepEqual(out.divisorHits,[]);console.log(base,out.leftProducts,out.companionProducts,out.directDivisions);
}

module.exports={easyFixedGeometry,easyFixedArithmetic,variableSeparation,quadraticTrace,tracePair};
