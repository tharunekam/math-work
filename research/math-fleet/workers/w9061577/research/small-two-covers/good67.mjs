import assert from 'node:assert/strict';
import {readFileSync} from 'node:fs';
const file=name=>JSON.parse(readFileSync(new URL(name,import.meta.url),'utf8'));
const forms=file('forms.json').filter(r=>r.j===67),J=67n;
const P=file('square-search-4096.json').rows.find(r=>r.j===67&&r.id===3).points[0];
const A=-36n*J**2n,B=216n*J**3n*(210768n-2n*J**3n+2n*J);
const p=13n,mod=n=>Number((BigInt(n)%p+p)%p),F13=Array.from({length:13},(_,i)=>i);
const squares=new Set(F13.map(w=>w*w%13));
const eval4=(f,s,t)=>f.reduce((a,n,i)=>a+BigInt(n)*s**BigInt(4-i)*t**BigInt(i),0n);
assert.equal(mod(A),12);assert.equal(mod(B),0);
assert.notEqual(mod(-16n*(4n*A**3n+27n*B**2n)),0);
const E=[], doubles=new Set();
for(const x of F13)for(const y of F13){
 if(mod(BigInt(y*y-x*x*x+x))!==0)continue;
 E.push([x,y]);
 if(y!==0)for(const u of F13){
   if(mod(BigInt(4*y*y*(u+2*x)-(3*x*x-1)**2))===0)doubles.add(u);
 }
}
assert.equal(E.length,7); assert.deepEqual([...doubles],[0]);
const classes=forms.map(r=>{
  assert.equal(mod(r.B),1);const images=[];
  for(let param=0;param<=13;param++){
    const s=BigInt(param===13?1:param),t=BigInt(param===13?0:1);
    const f=mod(eval4(r.F,s,t)),g=mod(eval4(r.G,s,t));
    if(!squares.has(f))continue;
    assert.equal(f===0,g!==0);
    images.push([param,f,g,f===0?'infinity':'(0,0)']);
  }
  return {id:r.id,images};
});
const source=forms.find(r=>r.id===3),s=BigInt(P.s),t=BigInt(P.t),w=BigInt(P.w);
assert.equal(eval4(source.F,s,t),w*w);
assert.equal(eval4(source.G,s,t)*BigInt(P.X[1]),BigInt(P.X[0])*BigInt(source.B)*w*w);
const [x,d]=P.X.map(BigInt),[y,e]=P.Y.map(BigInt);
assert.equal(y*y*d**3n,(x**3n+A*x*d*d+B*d**3n)*e*e);
assert.equal(mod(d),0);assert.notEqual(mod(x),0);
const cls=file('local-classes.json');assert(cls.checks.some(v=>v.j===67&&v.id===1&&v.q===8&&!v.admissible));
assert(cls.checks.some(v=>v.j===67&&v.id===2&&v.q===4489&&!v.admissible));
console.log(JSON.stringify({j:67,p:13,affineCurve:E,affineDoubleAbscissae:[...doubles],
 classes,representative:P,sourceCap:'all heights'},null,2));
