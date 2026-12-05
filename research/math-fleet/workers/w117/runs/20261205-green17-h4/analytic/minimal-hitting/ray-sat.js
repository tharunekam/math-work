function solveCNF(input,variables,budget,options={}) {
  const n=variables,order=Array.from({length:n},(_,v)=>v),a=new Int8Array(n),level=new Int32Array(n),reason=new Int32Array(n).fill(-1),seen=new Uint8Array(n),phase=new Uint8Array(n),value=new Float64Array(n),trail=[],limits=[],clauses=[],proof=[],watches=Array.from({length:2*n},()=>[]);
  let q=0,inc=1,conflicts=0,decisions=0,restarts=0,propagations=0,since=0,bound=80;
  const lit=v=>(Math.abs(v)-1)*2+(v<0?1:0),dim=v=>(1+(v>>>1))*(v&1?-1:1);
  function truth(l){return a[l>>>1]*(l&1?-1:1)}
  function set(l,why){let v=l>>>1;if(a[v])return truth(l)===1;a[v]=l&1?-1:1;phase[v]=l&1;level[v]=limits.length;reason[v]=why;trail.push(l);return true}
  function add(c){const id=clauses.length;clauses.push(c);if(c.length>=2){watches[c[0]].push(id);watches[c[1]].push(id)}return id}
  function prop(){while(q<trail.length){const l=trail[q++]^1,list=watches[l];propagations++;let j=0;for(let i=0;i<list.length;i++){const id=list[i],c=clauses[id];if(c[0]===l){c[0]=c[1];c[1]=l}if(c[1]!==l)throw Error('watch mismatch');const other=c[0];if(truth(other)===1){list[j++]=id;continue}
  let k=2;while(k<c.length&&truth(c[k])===-1)k++;if(k<c.length){c[1]=c[k];c[k]=l;watches[c[1]].push(id);continue}list[j++]=id;if(truth(other)===-1){for(let h=i+1;h<list.length;h++)list[j++]=list[h];list.length=j;return id}set(other,id)}list.length=j}return -1}
  function rollback(to){if(limits.length<=to)return;const mark=limits[to];for(let j=trail.length-1;j>=mark;j--){let v=trail[j]>>>1;a[v]=0;reason[v]=-1;level[v]=0}trail.length=mark;q=Math.min(q,mark);limits.length=to}
  function activity(v){value[v]+=inc;if(value[v]>1e80){for(let z=0;z<n;z++)value[z]*=1e-80;inc*=1e-80}}
  const units=[];for(const row of input){const c=row.map(lit),id=add(c);if(!c.length)return {result:20,proof:[[]],conflicts:0,decisions:0};if(c.length===1)units.push([c[0],id]);for(const l of c)value[l>>>1]+=1/c.length}
  phase.fill(1);for(const [u,id]of units)if(!set(u,id))return {result:20,proof:[[]],conflicts:0,decisions:0};
  function finish(result){const answer={result,conflicts,decisions,restarts,propagations};if(result===10){const assignment=Array.from(a);if(!input.every(row=>row.some(l=>assignment[Math.abs(l)-1]===(l>0?1:-1))))throw Error('invalid model');answer.red=assignment.flatMap((v,i)=>v===1?[i]:[])}if(result===20){proof.push([]);answer.proof=proof}return answer}
  while(true){let id=prop();if(id!==-1){conflicts++;since++;const here=limits.length;if(here===0)return finish(20);if(conflicts>budget)return finish(0);
    const learned=[-1],cleared=[];let pending=0,pivot=-1,at=trail.length-1;
    do{const c=clauses[id];for(const l of c){const v=l>>>1;if((pivot>=0&&v===(pivot>>>1))||seen[v]||!level[v])continue;seen[v]=1;cleared.push(v);activity(v);if(level[v]===here)pending++;else learned.push(l)}
    while(at>=0&&!seen[trail[at]>>>1])at--;if(at<0)throw Error('missing reason pivot');pivot=trail[at--];seen[pivot>>>1]=0;pending--;id=reason[pivot>>>1];if(pending>0&&id<0)throw Error('decision with unexplained edge');
    }while(pending);for(const v of cleared)seen[v]=0;
    learned[0]=pivot^1;let best=0,idx=1;for(let i=1;i<learned.length;i++){let l=level[learned[i]>>>1];if(l>best){best=l;idx=i}}
    if(learned.length>1){let t=learned[1];learned[1]=learned[idx];learned[idx]=t}if(options.proof!==false)proof.push(learned.map(dim));rollback(best);let newId=add(learned);if(!set(learned[0],newId))throw Error('bad asserting literal');inc/=0.95;
  }else if(since>=bound&&limits.length){rollback(0);restarts++;since=0;bound=Math.min(2500,Math.round(bound*1.3))}
  else{let best=-1,score=-1;for(const v of order)if(!a[v]&&value[v]>score){best=v;score=value[v]}if(best<0)return finish(10);limits.push(trail.length);decisions++;set(2*best+phase[best],-1)}}
}
function verifyDRUP(input,variables,derivations){
  const values=new Int8Array(variables+1),trail=[],w=Array.from({length:2*variables+1},()=>[]);let q=0,rootConflict=false,checked=0,tests=0;
  function truth(v){return values[Math.abs(v)]*(v>0?1:-1)}
  function enqueue(v){const s=truth(v);if(s===-1)return false;if(!s){values[Math.abs(v)]=v>0?1:-1;trail.push(v)}return true}
  function propagate(){while(q<trail.length){let falseLit=-trail[q++],list=w[variables+falseLit];for(let at=list.length-1;at>=0;at--){const c=list[at];let pos=c[0]===falseLit?0:1,other=c[1-pos];if(c[pos]!==falseLit)throw Error('watch');if(truth(other)===1)continue;let moved=false;for(let j=2;j<c.length;j++)if(truth(c[j])!==-1){const t=c[j];c[j]=falseLit;c[pos]=t;w[variables+t].push(c);list[at]=list[list.length-1];list.pop();moved=true;break}if(!moved&&!enqueue(other))return false}}return true}
  function permanent(r){if(rootConflict)return;if(r.some(x=>truth(x)===1))return;const active=r.filter(x=>truth(x)===0);if(!active.length){rootConflict=true;return}if(active.length===1){rootConflict=!enqueue(active[0])||!propagate();return}const c=[...active,...r.filter(x=>truth(x)<0)];w[variables+c[0]].push(c);w[variables+c[1]].push(c)}
  for(const r of input)permanent(r);
  for(const r of derivations){checked++;if(!rootConflict){const save=trail.length;let contradiction=false;for(const v of r)if(!enqueue(-v)){contradiction=true;break}if(!contradiction){tests++;contradiction=!propagate()}while(trail.length>save)values[Math.abs(trail.pop())]=0;q=save;if(!contradiction)throw Error('step '+checked+' is not RUP');permanent(r)}}
  if(!derivations.length||derivations.at(-1).length||!rootConflict)throw Error('no checked empty clause');
  return {checked,temporaryPropagations:tests};
}
function firstCNF(p,d){
 const red=[],blue=[],pair=[];
 for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)red.push([-a-1,-a-d-1,-a-2*d-1]);
 for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)blue.push(Array.from({length:17},(_,i)=>a+1+i*d));
 for(let d=1;d<140;d++)pair.push([-(279-2*d),-(279-d)]);
 const rows=[...red,...blue,...pair],neg=Array.from({length:557},()=>[]);
 rows.forEach((r,id)=>{for(const v of r)neg[278-v].push(id)});
 function cases(right){const out=[];for(let p=right?2:0;p<17;p++)for(let d=1;d<=17;d++)if(p%d+16*d<278){const u=[],x=n=>1+(right?277-n:n);u.push(x(p));for(let i=0;i<p;i++)u.push(-x(i));for(let j=0;j<17;j++)if(p%d+j*d!==p)u.push(-x(p%d+j*d));out.push([p,d,[...new Set(u)].sort((a,b)=>a-b)])}return out}
const l=cases(false).find(z=>z[0]===p&&z[1]===d);return [...rows,[-277],[-278],...l[2].map(v=>[v])]}
function rayCNF(p,d,q,e) {
 const red=[],blue=[],pair=[];
 for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)red.push([-a-1,-a-d-1,-a-2*d-1]);
 for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)blue.push(Array.from({length:17},(_,i)=>a+1+i*d));
 for(let d=1;d<140;d++)pair.push([-(279-2*d),-(279-d)]);
 const rows=[...red,...blue,...pair],neg=Array.from({length:557},()=>[]);
 rows.forEach((r,id)=>{for(const v of r)neg[278-v].push(id)});
 function cases(right){const out=[];for(let p=right?2:0;p<17;p++)for(let d=1;d<=17;d++)if(p%d+16*d<278){const u=[],x=n=>1+(right?277-n:n);u.push(x(p));for(let i=0;i<p;i++)u.push(-x(i));for(let j=0;j<17;j++)if(p%d+j*d!==p)u.push(-x(p%d+j*d));out.push([p,d,[...new Set(u)].sort((a,b)=>a-b)])}return out}
const l=cases(false).find(z=>z[0]===p&&z[1]===d),r=cases(true).find(z=>z[0]===q&&z[1]===e);if(!l||!r)throw Error('invalid rays');return [...rows,...l[2].map(x=>[x]),...r[2].map(x=>[x])]}
const fs=require("node:fs");const args=process.argv.slice(2).map(Number);
const joint=args.length===5;const [p,d]=args;const rows=joint?rayCNF(p,d,args[2],args[3]):firstCNF(p,d);
const answer=solveCNF(rows,278,args.at(-1));if(answer.result===20)answer.replay=verifyDRUP(rows,278,answer.proof);console.log(JSON.stringify(answer));
