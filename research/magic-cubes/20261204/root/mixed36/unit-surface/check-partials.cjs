'use strict';
const fs=require('node:fs'), path=require('node:path');
const dir=path.join(__dirname,'catalog');
const recorded=JSON.parse(fs.readFileSync(path.join(__dirname,'pair-partials.json'),'utf8'));
function checkPartials(recorded, getRow) {
  function icbrt(n){if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/3));for(;;){
    const y=(2n*x+n/(x*x))/3n;if(y>=x)return x;x=y;}}
  const filters=[97,127,139,151,109,157,103];
  const rows=[];
  for(const v of recorded) {
    const a=getRow(v.i).map(BigInt),b=getRow(v.j).map(BigInt),h=a[3]*b[3];
    const A=a.slice(0,3).map(z=>z*b[3]),B=v.permutation.map(k=>b[k]*a[3]);
    const residues=A.map((z,k)=>h**3n-z**3n-B[k]**3n);
    const C=residues.map(n=>{if(n<=0n)throw Error('nonpositive');const k=icbrt(n);return k**3n===n?k:null;});
    if(C.filter(z=>z!==null).length!==2)throw Error('cube count');
    const num=new Set([...A,...B,...C.filter(z=>z!==null)]).size;
    for(const p of filters){const pp=BigInt(p);if(h%pp===0n)continue;
      const cubes=new Set(Array.from({length:p},(_,t)=>BigInt(t)**3n%pp));
      if(residues.some(n=>!cubes.has(n%pp)))throw Error('failed prime test');}
    if(String(h)!==v.denominator||A.some((z,k)=>String(z)!==v.roots[0][k])||
       B.some((z,k)=>String(z)!==v.roots[1][k])||
       C.some((z,k)=>(z===null?null:String(z))!==v.roots[2][k])||
       residues.some((z,k)=>String(z)!==v.residuals[k])||num!==v.distinct_positive_roots)throw Error('receipt mismatch');
    rows.push({i:v.i,j:v.j,distinct_positive_roots:num});
  }
  return rows;
}
const wanted=new Set(recorded.flatMap(r=>[r.i,r.j])),lookup=new Map();
let i=0;
for(const name of fs.readdirSync(dir).sort()){
 const chunk=fs.readFileSync(path.join(dir,name),'utf8').trimEnd().split('\n');
 for(const row of chunk){ if(wanted.has(i))lookup.set(i,row.split('\t')); i++; }
}
console.log(JSON.stringify(checkPartials(recorded,i=>lookup.get(i))));
