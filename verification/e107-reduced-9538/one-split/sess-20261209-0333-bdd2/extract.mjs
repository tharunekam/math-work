import {readFileSync,writeFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {encode16,admissible} from '../e107-fleet/formula.mjs';

const file=p=>readFileSync(new URL(p,import.meta.url));
const sha=b=>createHash('sha256').update(b).digest('hex');
const files={'final':'../e107-fleet/final-best/Hybrid-optimized.lean','formula':'../e107-fleet/formula.mjs','replay':'../e107-fleet/replay.mjs'};
const sources=Object.fromEntries(Object.entries(files).map(([k,p])=>[k,sha(file(p))]));
if(sources.final!=='af6d6b48dae8b7fcdbd35a570a155189585e9195ecea82a47cf3abfbc35a88c8'||sources.formula!=='59a135f176e1498f1d793a299c5fdc1d484b0b3516537674c8cd81388df8ec8c'||sources.replay!=='e604de6fa104cc52c1df349d0558359604cf3974134e061d0c7a3cd8febc1914')throw Error('source pins');
const final=file(files.final).toString(),old=file(files.replay).toString();
const sourceInputs=old.slice(old.indexOf('function makeInputs'),old.indexOf('function replayCase'));
const {raw,inputs}=Function(sourceInputs+'; return makeInputs')()(final,encode16,admissible);
const direct=BigInt(final.match(/private def compactCaseMask : Nat := (0x[\da-f]+)/)[1]);
const byLiteral=Array.from({length:3852},()=>[]);
const baseUnits=[];
for(const [i,cl] of raw.entries()) {
  for(const l of cl)byLiteral[l].push(i);
  if(cl.length===1)baseUnits.push([cl[0],i]);
}
const maxVar=encode16().vars;
const val = new Uint16Array(maxVar+1), reason=new Int32Array(maxVar+1);
const levels=[];let consumed=0;
function assign(l,id) {val[l>>1]=l; reason[l>>1]=id;levels.push(l);}
function resetTo(n) {
  while(levels.length>n){const v=levels.pop()>>1;val[v]=0;reason[v]=-1;}
  consumed=n;
}
function propagate(){
  while(consumed<levels.length){
    const bad=levels[consumed++]^1;
    for(const i of byLiteral[bad]){
      let w=0,done=false;
      for(const l of raw[i]){
        const a=val[l>>1];
        if(a===l){done=true;break;}
        if(!a){if(w){done=true;break;}w=l;}
      }
      if(done)continue;
      if(!w)return i;
      assign(w,i);
    }
  }
  return -1;
}
function explain(db,conflict){
  const parents=[conflict], cur=new Set(db[conflict]);
  for(let i=levels.length-1;i>=0;i--){
    const lit=levels[i];
    if(!cur.has(lit^1))continue;
    const id=reason[lit>>1], row=db[id];
    if(!row||!row.includes(lit))throw Error('missing unit antecedent');
    const clash=row.filter(v=>cur.has(v^1));
    if(clash.length!==1||clash[0]!==lit)throw Error('ambiguous pivot');
    parents.push(id);cur.delete(lit^1);
    for(const a of row)if(a!==lit)cur.add(a);
  }
  if(cur.size)throw Error('open resolvent');
  return parents;
}
function masks(cl){let pos=0n,neg=0n;for(const v of cl){if(v%2)neg|=1n<<BigInt(v>>1);else pos|=1n<<BigInt(v>>1);}return [pos,neg];}
const baseMasks=raw.map(masks);
function independent(db,ids){
  if(ids.length<2||!ids.includes(9552)||ids.some(i=>!Number.isInteger(i)||i<0||i>9552))throw Error('invalid parent list');
  let [p,n]=db[ids[0]];
  for(const id of ids.slice(1)){
    const [q,m]=db[id];const x=p&m,y=q&n;
    if(!x===!y)throw Error('wrong number of pivot directions');
    let bit=x||y;if((bit&(bit-1n))!==0n)throw Error('not a sole pivot');
    if(x){p=(p^bit)|q;n=n|(m^bit);}else{p=(q^bit)|p;n=m|(n^bit);}
  }
  if(p||n)throw Error('bit-mask replay did not refute the branch');
}
const outPath=process.argv[2]||'one-split.json',start=Number(process.argv[3]||0),end=Number(process.argv[4]||990),budget=Number(process.argv[5]||1);
let rows=[],tried=0,nonDirect=0;
for(let i=start;i<end;i++){
  if(direct>>BigInt(i)&1n)continue;
  nonDirect++;
  const {word,units,choices}=inputs(i);const db=raw.concat(units.map(x=>[x]));if(db.length!==9552)throw Error('layout');
  resetTo(0);
  for(const [l,id] of baseUnits.concat(units.map((l,j)=>[l,9538+j]))){
    if(val[l>>1]===(l^1))throw Error('original contradictory units');
    if(!val[l>>1])assign(l,id);
  }
  if(propagate()!==-1)throw Error('unexpected original direct case');
  const before=levels.length;const hints=choices.map(l=>l>>1);
  const candidates=[...new Set(hints.concat(Array.from({length:maxVar},(_,i)=>i+1)))].filter(v=>!val[v]);
  for(const v of candidates.slice(0,budget)){
    tried++;
    const chains=[];
    for(const lit of [2*v,2*v+1]){
      resetTo(before);assign(lit,9552);db[9552]=[lit];
      const bad=propagate();if(bad<0)break;
      const chain=explain(db,bad);
      independent(baseMasks.concat(units.map(l=>masks([l])),[masks([lit])]),chain);
      chains.push(chain);
    }
    if(chains.length===2){rows.push({caseIndex:i,word,pivot:v,trueParents:chains[0],falseParents:chains[1]});break;}
  }
}
const packet={sources,range:[start,end],checkedNonDirect:nonDirect,maximumPivotsPerCase:budget,testedPivots:tried,zeroBasedRows:true,rowLayout:{selected:[0,9537],caseUnits:[9538,9551],splitUnit:9552},polarity:'trueParents uses the unit [2*pivot] and falseParents uses [2*pivot+1]. Each list starts with its initial clause and resolves the other parent clauses in order.',rows};
writeFileSync(outPath,JSON.stringify(packet)+'\n');
console.log(JSON.stringify({cases:rows.length,nonDirect,tried,indices:rows.slice(0,8).map(r=>[r.caseIndex,r.word,r.pivot,r.trueParents.length,r.falseParents.length]),bytes:JSON.stringify(packet).length}));
