import {readFileSync,writeFileSync,mkdirSync} from "node:fs";
import {join} from "node:path";

function gramCensus(inputs) {
  const abs=x=>x<0n?-x:x;
  const gcd=(a,b)=>{a=abs(a);b=abs(b);while(b){const z=a%b;a=b;b=z}return a};
  const lcm=(a,b)=>a/gcd(a,b)*b;
  const trim=a=>{while(a.length&&a[a.length-1]===0n)a.pop();return a};
  const add=(a,b)=>trim(Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0n)+(b[i]||0n)));
  const neg=a=>a.map(x=>-x),sub=(a,b)=>add(a,neg(b));
  const mul=(a,b)=>{if(!a.length||!b.length)return [];let v=Array(a.length+b.length-1).fill(0n);for(let i=0;i<a.length;i++)for(let j=0;j<b.length;j++)v[i+j]+=a[i]*b[j];return trim(v)};
  const scale=(k,a)=>trim(a.map(x=>k*x));
  function primitive(a){if(!a.length)return [];let d=a.reduce(gcd,0n)*(a.at(-1)<0n?-1n:1n);return a.map(x=>x/d)}
  const frac=s=>{let [n,d='1']=String(s).split('/');return [BigInt(n),BigInt(d)]};
  const coeffs=p=>(Array.isArray(p)?p:[p]).map(frac);
  function divide(P,F){let R=P,Q=[],s=1n,lc=F.at(-1);
    while(R.length>=F.length){let k=R.length-F.length,t=R.at(-1),u=Array(k).fill(0n).concat([t]);R=sub(scale(lc,R),mul(u,F));Q=add(scale(lc,Q),u);s*=lc;}
    return {R,Q,s}}
  const as=a=>a.map(String);const pool=[],index=new Map(),families=[],basisPolys=new Set();let checks=0,identical=0,modular=0,pivots={},degrees={},byOrder={};
  for(const row of inputs){
    const {n,pattern,orbit,word,solution}=row,raw=solution.lengths.map(coeffs),den=raw.flat().reduce((z,p)=>lcm(z,p[1]),1n);
    const labs=raw.map(p=>trim(p.map(([a,b])=>a*(den/b))));
    const ff=solution.f?coeffs(solution.f):[[0n,1n],[1n,1n]];
    const fd=ff.reduce((z,p)=>lcm(z,p[1]),1n),F=primitive(trim(ff.map(([u,v])=>u*(fd/v))));
    if(labs.some(x=>x.length>F.length-1))throw Error('nonreduced lengths');
    let D=Array.from({length:n},()=>Array.from({length:n},()=>[])),k=0;
    for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=labs[word[k++]];
    if(k!==word.length)throw Error('edge word length');
    const G=D.map((r,i)=>r.map((d,j)=>sub(add(D[0][i],D[0][j]),d)));
    let a,b,H,A,B,C;
    search:for(a=1;a<n;a++)for(b=a+1;b<n;b++){A=G[a][a];B=G[b][b];C=G[a][b];H=sub(mul(A,B),mul(C,C));if(divide(H,F).R.length)break search}
    if(a>=n||b>=n)throw Error('no Gram frame');
    const frameKey=[a,b].join(',');pivots[frameKey]=(pivots[frameKey]||0)+1;
    const hkey=as(F).join(',')+':'+as(primitive(H)).join(',');basisPolys.add(hkey);
    let witnesses=[];
    for(let i=0;i<n;i++)for(let j=i;j<n;j++){
      const ai=G[a][i],aj=G[a][j],bi=G[b][i],bj=G[b][j];
      const P=primitive(sub(add(mul(H,G[i][j]),mul(C,add(mul(ai,bj),mul(bi,aj)))),add(mul(B,mul(ai,aj)),mul(A,mul(bi,bj)))));
      checks++;
      if(!P.length){identical++;witnesses.push(-1);continue}
      modular++;let key=as(F).join(',')+':'+as(P).join(',');
      if(!index.has(key)){let d=divide(P,F);if(d.R.length||sub(scale(d.s,P),mul(F,d.Q)).length)throw Error('nonzero Gram residual for '+[n,pattern,orbit,i,j]);
        let idx=pool.length;index.set(key,idx);pool.push({F:as(F),P:as(P),Q:as(d.Q),multiplier:String(d.s)});degrees[P.length-1]=(degrees[P.length-1]||0)+1;}
      witnesses.push(index.get(key));
    }
    byOrder[n]=(byOrder[n]||0)+n*(n+1)/2;
    families.push({n,pattern,orbit,pivot:[a,b],lengthDenominator:String(den),basisModulus:as(F),basisDeterminant:as(H),entries:witnesses});
  }
  return {summary:{orbits:inputs.length,checks,formalPolynomialIdentities:identical,fieldIdentities:modular,distinctFieldIdentities:pool.length,distinctFramePolynomials:basisPolys.size,byOrder,pivotCounts:pivots,primitiveIdentityDegrees:degrees},identities:pool,orbits:families}
}

const [root,lookup,out]=process.argv.slice(2);
const read=name=>JSON.parse(readFileSync(name,"utf8"));
const p9=read(join(root,"certificates/L9.json")).patterns;
const p10=read(join(root,"data/L10.json")).patterns;
const s9=read(join(root,"fifteen/solutions9.json")).by_pattern;
const s10=read(join(root,"data/solutions.json"));
const input=read(lookup).map(([n,pattern,orbit])=>({n,pattern,orbit,
  word:(n===9?p9:p10)[pattern],solution:n===9?s9[pattern].solutions[orbit]:s10[pattern][orbit]}));
const result=gramCensus(input);
if(result.summary.orbits!==699||result.summary.checks!==33745)throw Error("incomplete input census");
mkdirSync(out,{recursive:true});
for(const name of ["summary","orbits","identities"])writeFileSync(join(out,"gram-"+name+".json"),JSON.stringify(result[name])+"\n");
console.log(JSON.stringify(result.summary));
