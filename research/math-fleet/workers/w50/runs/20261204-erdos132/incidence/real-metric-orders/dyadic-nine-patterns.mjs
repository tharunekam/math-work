import { readFileSync } from 'node:fs';
import { createHash } from 'node:crypto';
import assert from 'node:assert/strict';
import { join } from 'node:path';

// Supply the seven-distances folder of alonamit1729/planar-distance-sets,
// exact commit f60293a1805d5574a842e128c09d9d1d884dc78c (g7-v1).
function readInput(rel,blob) {
  const bytes=readFileSync(join(process.argv[2],rel));
  const header = Buffer.from('blob '+bytes.length+String.fromCharCode(0));
  const actual = createHash('sha1').update(header).update(bytes).digest('hex');
  assert.equal(actual,blob); return JSON.parse(bytes);
}


function arithmetic(rad=0n){
 const abs=x=>x<0n?-x:x;
 function gcd(a,b){a=abs(a);b=abs(b);while(b){const r=a%b;a=b;b=r}return a}
 function q(a,b=0n,d=1n){a=BigInt(a);b=BigInt(b);d=BigInt(d);if(d===0n)throw Error('zero denominator');if(!rad)b=0n;const g=gcd(gcd(a,b),d)*(d<0n?-1n:1n);return [a/g,b/g,d/g]}
 const n=x=>Array.isArray(x)?x:q(x);
 const add=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*f+c*d,b*f+c*e,c*f)};
 const neg=x=>{const[a,b,c]=n(x);return q(-a,-b,c)};
 const sub=(x,y)=>add(x,neg(y));
 const mul=(x,y)=>{const [a,b,c]=n(x),[d,e,f]=n(y);return q(a*d+rad*b*e,a*e+b*d,c*f)};
 const div=(x,y)=>{const [a,b,c]=n(y);return mul(x,q(c*a,-c*b,a*a-rad*b*b))};
 const eq=(x,y)=>{const [a,b]=sub(x,y);return a===0n&&b===0n};
 const sign=x=>{const [a,b]=n(x);if(!b)return Math.sign(Number(a));if(!a)return Math.sign(Number(b));if((a>0n)===(b>0n))return a>0n?1:-1;return (a>0n?1:-1)*Math.sign(Number(a*a-rad*b*b))};
 const show=x=>{const [a,b,c]=n(x);return b?'('+a.toString()+'+'+b.toString()+'sqrt('+rad.toString()+'))/'+c.toString():c===1n?a.toString():a.toString()+'/'+c.toString()};
 return {q,add,sub,mul,div,eq,sign,show,rad};
}

function nineDyadicWords(words) {
 const edges=[];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++)edges.push([i,j]);
 const fits=[];
 for(let id=0;id<words.length;id++){
   const w=words[id],h=Math.max(...w)+1;
   if(h!==4&&h!==5)continue;
   for(let m=1;m<(1<<h);m++){
     const inner=[...Array(h).keys()].filter(x=>m>>x&1);if(inner.length!==h-3)continue;
     const cell=Array.from({length:9},(_,i)=>i);
     for(let e=0;e<36;e++)if(inner.includes(w[e])){const [i,j]=edges[e],v=cell[j],u=cell[i];for(let a=0;a<9;a++)if(cell[a]===v)cell[a]=u}
     if(new Set(cell).size!==4||cell.some(z=>cell.filter(c=>c===z).length>3))continue;
     if(!edges.every(([i,j],e)=>(cell[i]===cell[j])===inner.includes(w[e])))continue;
     fits.push({id,inner,cell});
   }
 }return fits
}

function lastDyadicPalette(){
 const F=arithmetic(3n),{q,add,sub,mul,eq,sign,show}=F;
 const square=x=>mul(x,x),abs=x=>sign(x)<0?sub(0,x):x;
 const rows=[];
 for(const palette of [[q(2,-1,2),q(1,0,2),q(1),q(2,1,2),q(3)]]){
   const maxima=new Map();let visited=0;
   for(const m of palette){const allowed=palette.filter(d=>sign(sub(m,d))>=0),pool=[];
     for(const e of allowed)for(const f of allowed){const u=add(sub(e,f),m),v=sub(mul(4,mul(m,e)),square(u));
       if(sign(v)<0)continue;pool.push([u,v]);if(sign(v)>0)pool.push([u,sub(0,v)])
     }
     const match=(a,b,d)=>{const h=sub(add(square(sub(a[0],b[0])),add(abs(a[1]),abs(b[1]))),mul(4,mul(m,d))),prod=mul(a[1],b[1]);return sign(h)===sign(prod)&&eq(square(h),mul(4,abs(prod)))};
     const code=(a,b)=>allowed.findIndex(d=>match(a,b,d));
     function visit(chosen,available,counts){
       visited++;const s=chosen.length,rec=maxima.get(s)||palette.map(()=>0);counts.forEach((n,i)=>rec[i]=Math.max(rec[i],n));maxima.set(s,rec);
       for(let i=0;i<available.length;i++){const x=available[i],cs=counts.slice();
         for(const v of chosen){const j=code(x,v);if(j<0)throw Error('missing compatibility');cs[j]++}
         visit([...chosen,x],available.slice(i+1).filter(w=>code(w,x)>=0),cs)
       }
     }
     const c=palette.map(x=>Number(eq(x,m)));visit([[q(0),q(0)],[mul(2,m),q(0)]],pool,c);
   }
   const fixed=palette.map((x,i)=>[x,i]).filter(([_,i])=>[...maxima].every(([s,r])=>r[i]<=s)).map(([x])=>show(x));
   rows.push({squaredPalette:palette.map(show),anchoredSubsets:visited,maximumFrequenciesBySize:Object.fromEntries([...maxima].sort((a,b)=>a[0]-b[0])),universallySparse:fixed});
 }
 return rows
}

function checkNine(words, solutions) {
  const screened=nineDyadicWords(words);
  const ids=screened.map(x=>[x.id,x.inner]);
  if(JSON.stringify(ids)!==JSON.stringify([[3,[3,4]],[61,[3]],[123,[1]],[330,[2]]]))throw Error('unexpected word');
  const lengths=[
    ['1','3/7','1/7','4/7','12/7'], ['1','3/7','1/7','4/7'],
    [['1','0'],['1/2','1/2'],['1/4','1/4'],['0','1']], ['1','7/3','4/3','1/3']
  ];
  const matches=screened.map((v,i)=>{
    const e=solutions[v.id];
    if(!e.solutions||e.solutions.length!==1)throw Error('missing rigid solution');
    const z=e.solutions[0];
    if(JSON.stringify(z.lengths)!==JSON.stringify(lengths[i])||
       JSON.stringify(z.f)!==JSON.stringify(i===2?['1','-14','1']:null))throw Error('length solution mismatch');
    return {...v,lengths:z.lengths,modulus:z.f};
  });
  return {sourcePatterns:words.length,matches,quadraticPalette:lastDyadicPalette()};
}

const words=readInput('certificates/L9.json','1af9e30a2612fa9bbd7264b56d7a6e232ee03d31').patterns;
const rows=readInput('fifteen/solutions9.json','5ce4dbc4d289fea9be3faa707068c88035da2a5d').by_pattern;
console.log(JSON.stringify(checkNine(words,rows),null,2));
