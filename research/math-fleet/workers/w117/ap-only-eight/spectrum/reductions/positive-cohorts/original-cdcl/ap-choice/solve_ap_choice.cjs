'use strict';
const fs = require('node:fs');
const crypto = require('node:crypto');
function solveCDCL(original, guard, maxConflicts, opts={}) {
 const n=278, rows=[null], watch=Array.from({length:557},()=>[]), wpos=[null];
 const values=new Int8Array(n+1),level=new Int32Array(n+1),reason=new Int32Array(n+1),phase=new Int8Array(n+1).fill(-1),activity=new Float64Array(n+1),trail=[],bound=[],learned=[],seen=new Uint8Array(n+1);
 let next=0,inc=1,conflicts=0,decisions=0,restarts=0,nextRestart=110;

 const positiveRows=original.filter(r=>r.length>=2 && r.every(v=>v>0)), byCell=Array.from({length:n+1},()=>[]), hits=new Uint8Array(positiveRows.length),left=Uint16Array.from(positiveRows,r=>r.length), maxSize=Math.max(...positiveRows.map(v=>v.length)), bins=Array.from({length:maxSize+1},()=>new Uint32Array(Math.ceil(positiveRows.length/32)));
 const toggle=(k,i,on)=>{const j=i>>>5,mask=1<<(i&31);if(on)bins[k][j]|=mask;else bins[k][j]&=~mask};
 for(let i=0;i<positiveRows.length;i++){toggle(left[i],i,true);for(const cell of positiveRows[i])byCell[cell].push(i)}
 function markPositive(x,dir){for(const i of byCell[Math.abs(x)]){if(!hits[i])toggle(left[i],i,false);left[i]-=dir;if(x>0)hits[i]+=dir;if(!hits[i])toggle(left[i],i,true)}}
 function chooseAP(){for(let k=2;k<bins.length;k++){const masks=bins[k];let found=0,best=0,current=-1;for(let j=0;j<masks.length;j++){let bits=masks[j];while(bits){const bit=bits&-bits,i=32*j+31-Math.clz32(bit);bits^=bit;for(const v of positiveRows[i])if(!values[v]){const score=activity[v]+1e-8*byCell[v].length;if(score>current){current=score;best=v}}if(++found>=(opts.candidates||4))return best}}
 if(found)return best}return 0}

 const val=x=>Math.sign(x)*values[Math.abs(x)];
 function enqueue(x,why){const before=val(x);if(before)return before>0;const v=Math.abs(x);markPositive(x,1);values[v]=Math.sign(x);phase[v]=Math.sign(x);level[v]=bound.length;reason[v]=why;trail.push(x);return true}
 function attach(row){const id=rows.length;rows.push(row);wpos.push([0,row.length>1?1:0]);if(row.length>1){watch[278+row[0]].push(id);watch[278+row[1]].push(id)}return id}
 for(const row of original)attach(row);
 for(const g of guard){if(!enqueue(g,0))throw Error('incompatible assumptions')}
 for(let i=1;i<rows.length;i++)if(rows[i].length===1&&!enqueue(rows[i][0],i))throw Error('initial contradictory assumption');
 function propagate(){
  while(next<trail.length){const lit=-trail[next++],bucket=watch[278+lit];let i=0;
   while(i<bucket.length){const h=bucket[i],row=rows[h],o=wpos[h],s=row[o[0]]===lit?0:1;if(row[o[s]]!==lit)throw Error('watch mismatch');
    const other=o[s^1];if(val(row[other])>0){i++;continue}
    let k=0;while(k<row.length&&(k===other||val(row[k])<0))k++;
    if(k<row.length){o[s]=k;bucket[i]=bucket.at(-1);bucket.pop();watch[278+row[k]].push(h);continue}
    if(!enqueue(row[other],h))return h;i++;
   }
  }return 0
 }
 function cancel(target){while(bound.length>target){const first=bound.pop();while(trail.length>first){const lit=trail.pop(),x=Math.abs(lit);markPositive(lit,-1);values[x]=0;reason[x]=0;level[x]=0}}next=trail.length}
 function globalRow(local){const q=new Set(local);for(const t of guard)q.add(-t);return [...q]}
 function hints(clause,conflict){const known=new Set([...guard,...clause.map(x=>-x)]),hs=[];
  function prove(t){if(known.has(t))return;const c=reason[Math.abs(t)];if(!c)throw Error('uncut decision '+t);if(val(t)<=0)throw Error('invalid stored implication');for(const u of rows[c])if(u!==t)prove(-u);known.add(t);hs.push(c)}
  for(const x of rows[conflict])prove(-x);hs.push(conflict);return hs
 }
 function analyze(conflict){const cs=[0],touched=[];let paths=0,p=0,idx=trail.length-1,c=conflict;
  while(true){for(const x of rows[c]){const v=Math.abs(x);if(v===Math.abs(p)||seen[v]||level[v]===0)continue;seen[v]=1;touched.push(v);activity[v]+=inc;if(level[v]===bound.length)paths++;else cs.push(x)}
   do{if(idx<0)throw Error('broken conflict');p=trail[idx--]}while(!seen[Math.abs(p)]);seen[Math.abs(p)]=0;paths--;if(!paths)break;c=reason[Math.abs(p)];if(!c)throw Error('unexplained predecessor');
  }
  for(const v of touched)seen[v]=0;cs[0]=-p;let second=1,back=0;for(let i=1;i<cs.length;i++)if(level[Math.abs(cs[i])]>back){second=i;back=level[Math.abs(cs[i])]}if(cs.length>1)[cs[1],cs[second]]=[cs[second],cs[1]];return [cs,back]
 }
 while(conflicts<maxConflicts){const c=propagate();
  if(c){conflicts++;if(!bound.length){const h=hints([],c);learned.push({row:globalRow([]),hints:h});return {status:'excluded',conflicts,decisions,restarts,learned}}
   const [row,back]=analyze(c),h=hints(row,c);learned.push({row:globalRow(row),hints:h});cancel(back);const why=attach(row);if(!enqueue(row[0],why))throw Error('nonasserting learned clause');
   inc/=0.954;if(inc>1e70){for(let v=1;v<=n;v++)activity[v]*=1e-70;inc*=1e-70}
   if(conflicts===nextRestart){cancel(0);restarts++;nextRestart+=Math.min(800,100+restarts*12)}continue
  }
  let best=chooseAP(),choseAP=best!==0,score=-1;if(!best)for(let v=1;v<=n;v++)if(!values[v]&&activity[v]>score){score=activity[v];best=v}
  if(!best){const model=Array.from({length:n},(_,i)=>values[i+1]>0);if(original.some(c=>!c.some(x=>model[Math.abs(x)-1]===(x>0))))throw Error('bad model');return {status:'model',conflicts,decisions,model}}
  decisions++;bound.push(trail.length);enqueue(choseAP && (opts.redPhase!==false) ? best : (phase[best]>0?best:-best),0)
 }
 return {status:'bounded',conflicts,decisions,restarts,clauseCount:learned.length}
}
function minimizeRUP(input,records){const db=input.slice(),out=[];for(const [i,r] of records.entries()){const state=new Int8Array(279),support=Array(279).fill(0n),which=new Int32Array(279).fill(-1),events=[];for(const [j,x] of r.row.entries()){const v=Math.abs(x);state[v]=-Math.sign(x);support[v]=1n<<BigInt(j)}let final=null;for(const h of r.hints){const active=db[h-1];let open=0,cell=0,mask=0n,satisfied=false;const parent=[];for(const x of active){const v=Math.abs(x),status=Math.sign(x)*state[v];if(status>0){satisfied=true;break}if(!status){cell=x;open++;continue}mask|=support[v];if(which[v]>=0)parent.push(which[v])}if(satisfied)continue;if(open>1)throw Error('strengthened replay lost reason '+i);const j=events.length;events.push({h,parent});if(!open){const reached=new Set([j]);for(let e=j;e>=0;e--)if(reached.has(e))for(const p of events[e].parent)reached.add(p);const hs=events.filter((_,k)=>reached.has(k)).map(z=>z.h);final={row:r.row.filter((_,k)=>mask&(1n<<BigInt(k))),hints:hs};break}const v=Math.abs(cell);state[v]=Math.sign(cell);support[v]=mask;which[v]=j}if(!final)throw Error('no minimized conflict '+i);db.push(final.row);out.push(final)}
const used=new Set([out.length-1]);for(let i=out.length-1;i>=0;i--)if(used.has(i))for(const h of out[i].hints)if(h>input.length)used.add(h-input.length-1);const ids=[...used].sort((a,b)=>a-b),m=new Map(ids.map((x,i)=>[input.length+x+1,input.length+i+1]));return ids.map(i=>({row:out[i].row,hints:out[i].hints.map(j=>j<=input.length?j:m.get(j))}))}
function checkPositive(db,clause,hints){const f=new Set(clause.map(x=>-x));for(let i=0;i<hints.length;i++){const c=db[hints[i]-1];if(!c)throw Error('unavailable antecedent');const a=[];for(const x of c){if(f.has(x))throw Error('satisfied antecedent');if(!f.has(-x))a.push(x)}if(a.length===1)f.add(a[0]);else if(a.length===0&&i===hints.length-1)return true;else throw Error('non-unit antecedent '+hints[i])}throw Error('missing conflict')}
if (require.main === module) {
  const [originalPath, guardJson, capNumber, prefix] = process.argv.slice(2);
  const original = fs.readFileSync(originalPath);
  if (crypto.createHash('sha256').update(original).digest('hex') !== '0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729') throw Error('canonical original SHA mismatch');
  const input = original.toString().split(/\r?\n/).filter(x => /^-?\d/.test(x)).map(x => x.trim().split(/\s+/).map(Number).slice(0,-1));
  const guard = JSON.parse(guardJson), cap = Number(capNumber);
  const started = Date.now(), work = solveCDCL(input, guard, cap);
  const receipt = {guard, cap, status:work.status, conflicts:work.conflicts, decisions:work.decisions, restarts:work.restarts};
  if (work.status === 'excluded') {
    let database = input.slice();
    for (const record of work.learned) { checkPositive(database,record.row,record.hints); database.push(record.row); }
    const result = minimizeRUP(input,work.learned);
    database = input.slice();
    const lines = [];
    for (const record of result) {
      checkPositive(database,record.row,record.hints);
      database.push(record.row);
      lines.push([database.length,...record.row,0,...record.hints,0].join(' '));
    }
    if (!result.at(-1).row.every(x => guard.includes(-x))) throw Error('target not a subset of the original guard');
    const lrat = lines.join('\n')+'\n';
    fs.writeFileSync(prefix+'.lrat',lrat);
    Object.assign(receipt,{original_additions:work.learned.length, retained_additions:result.length, hints:result.reduce((a,x)=>a+x.hints.length,0), final_clause:result.at(-1).row, lrat_sha256:crypto.createHash('sha256').update(lrat).digest('hex')});
  }
  receipt.elapsed_ms = Date.now()-started;
  fs.writeFileSync(prefix+'.json',JSON.stringify(receipt,null,2)+'\n');
  console.log(JSON.stringify(receipt));
}
module.exports={solveCDCL,minimizeRUP,checkPositive};
