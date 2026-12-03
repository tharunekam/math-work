/** Independently check positive-hint text LRAT by reverse unit propagation. */
import fs from 'node:fs';
import readline from 'node:readline';

function requireThat(ok,message) {
  if(!ok) throw Error(message);
}
async function* lines(path) {
  const input=fs.createReadStream(path,{encoding:'ascii'});
  yield* readline.createInterface({input,crlfDelay:Infinity});
}
function ints(parts) {
  return parts.map(s=>{
    const v=Number(s);
    requireThat(Number.isSafeInteger(v),'Noninteger proof token');
    return v;
  });
}

const [cnf,proof]=process.argv.slice(2), clauses=[null];
let variables=0,nclauses=0;
for await (const raw of lines(cnf)) {
  const line=raw.trim();
  if(!line||line.startsWith('c'))continue;
  const parts=line.split(/\s+/);
  if(parts[0]==='p') {
    requireThat(!variables&&parts[1]==='cnf','Bad header');
    [variables,nclauses]=ints(parts.slice(2));
  } else {
    const row=ints(parts);
    requireThat(row.pop()===0&&row.every(x=>x!==0&&Math.abs(x)<=variables),'Bad CNF row');
    clauses.push(Int32Array.from(row));
  }
}
requireThat(clauses.length===nclauses+1,'Wrong clause count');
const assign=new Int32Array(variables+1);
let stamp=0,proved=false,last=nclauses;
for await (const raw of lines(proof)) {
  const line=raw.trim();
  if(!line||line.startsWith('c'))continue;
  const parts=line.split(/\s+/);
  if(parts[1]==='d'){
    const ids=ints(parts.slice(2));requireThat(ids.pop()===0,'Bad deletion');
    for(const id of ids) {
      requireThat(id>0&&clauses[id],'Deleted absent clause');
      clauses[id]=null;
    }
    continue;
  }
  const row=ints(parts),id=row[0],end=row.indexOf(0,1);
  requireThat(id>last&&end>=1&&row.pop()===0,'Bad addition');
  last=id;stamp++;
  const added=row.slice(1,end);
  for(const v of added) {
    const k=Math.abs(v);
    requireThat(k<=variables&&k>0,'Bad literal');
    const val=v>0?-stamp:stamp;
    requireThat(assign[k]!==-val,'Tautologous new clause unsupported');
    assign[k]=val;
  }
  let conflict=false;
  for(let j=end+1;j<row.length;j++) {
    const h=row[j],ref=clauses[h];
    requireThat(h>0&&ref,'Unknown hint or RAT step');
    let un=0;
    for(const v of ref) {
      const val=assign[Math.abs(v)]*(v>0?1:-1);
      requireThat(val!==stamp,'Hint clause already satisfied at '+id);
      if(val===-stamp)continue;
      requireThat(un===0,'Nonunit hint at '+id);
      un=v;
    }
    if(!un){
      requireThat(j===row.length-1,'Trailing hints after conflict');
      conflict=true;break;
    }
    assign[Math.abs(un)]=un>0?stamp:-stamp;
  }
  requireThat(conflict,'Missing final contradiction at '+id);
  clauses[id]=Int32Array.from(added);
  if(!added.length)proved=true;
}
requireThat(proved,'Missing empty clause');
console.log(JSON.stringify({cnf,proof,inputClauses:nclauses,derived:stamp,empty:true}));
