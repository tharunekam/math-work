import assert from "node:assert/strict";
import { readFileSync } from "node:fs";

const packet=JSON.parse(readFileSync(process.argv[2] || new URL("independent-rup.json",import.meta.url),"utf8"));
const triple=(a,b,c)=>1+256*a+16*b+c;
function sourceClause([kind,...t]) {
  const increasing=(...a)=>a.every((v,i)=>Number.isInteger(v)&&0<=v&&v<16&&(!i||a[i-1]<v));
  if(kind==="fix") {
    const [s,a,b,c]=t;
    const allowed=[[-1,6,7,8],[-1,7,8,9],[1,5,6,7],[1,8,9,10],[-1,12,13,14],
      [1,6,9,11],[-1,1,2,3],[-1,7,8,11],[1,5,6,9],[1,11,13,14],[1,7,9,12]];
    assert(allowed.some(z=>z.join()===t.join()));
    return [s*triple(a,b,c)];
  }
  if(kind==="pac") {
    const [a,b,c,d,skip,s]=t;assert(increasing(a,b,c,d)&&0<=skip&&skip<4&&Math.abs(s)===1);
    const terms=[triple(a,b,c),triple(a,b,d),triple(a,c,d),triple(b,c,d)].filter((_,j)=>j!==skip);
    return terms.map((x,i)=>(i===1?-s:s)*x);
  }
  if(kind==="cup"||kind==="cap") {
    assert.equal(t.length,kind==="cup"?5:6);assert(increasing(...t));
    return t.slice(2).map((_,i)=>(kind==="cap"?1:-1)*triple(...t.slice(i,i+3)));
  }
  if(kind==="mixA") {
    const [a,b,x,y,u,v]=t;assert(increasing(a,x,y,b)&&increasing(a,u,v,b));
    return [-triple(a,x,y),-triple(x,y,b),triple(a,u,v),triple(u,v,b)];
  }
  assert.equal(kind,"mixB");
  const [a,b,x,u,v,w]=t;assert(increasing(a,x,b)&&increasing(a,u,v,w,b));
  return [-triple(a,x,b),triple(a,u,v),triple(u,v,w),triple(v,w,b)];
}
const {sources,clauses,inferences}=packet;
assert.equal(clauses.length,sources.length+inferences.length);
for(let i=0;i<sources.length;i++)assert.deepEqual(clauses[i],sourceClause(sources[i]));
let propagations=0;
for(let j=0;j<inferences.length;j++) {
  const i=j+sources.length,vals=new Map();
  function put(l) {const v=Math.abs(l);assert(!vals.has(v)||vals.get(v)===Math.sign(l));vals.set(v,Math.sign(l));}
  for(const l of clauses[i])put(-l);
  function value(l) {return (vals.get(Math.abs(l))||0)*Math.sign(l);}
  for(const [l,k] of inferences[j].steps) {
    assert(Number.isInteger(k)&&0<=k&&k<i);assert(clauses[k].includes(l));
    assert(clauses[k].every(x=>x===l||value(x)===-1));
    put(l);propagations++;
  }
  const k=inferences[j].end;
  assert(Number.isInteger(k)&&0<=k&&k<i&&clauses[k].every(x=>value(x)===-1));
}
assert.deepEqual(clauses.at(-1),[]);
console.log("Verified",sources.length,"exact source clauses and",inferences.length,"learned clauses, including the empty clause, with",propagations,"literal propagations.");
