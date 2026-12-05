'use strict';
// Positive-LRAT certificates for each of the nine exact folded central colors.
// The original 21,602 rows retain their literal and row identifiers for Lean.
const fs = require('node:fs'); const path=require('node:path'); const crypto=require('node:crypto');
function originalRows(){let rs=[];for(let d=1;d<=138;d++)for(let a=0;a+2*d<278;a++)rs.push([-(1+a),-(1+a+d),-(1+a+2*d)]);for(let d=1;d<=17;d++)for(let a=0;a+16*d<278;a++)rs.push(Array.from({length:17},(_,j)=>1+a+j*d));for(let d=1;d<=139;d++)rs.push([-(279-2*d),-(279-d)]);rs.push([-278],[-277],Array.from({length:15},(_,k)=>262+k));return rs}
const fold = ()=>{let rows=originalRows(),seen=new Set(),cl=[],ids=[];for(let i=0;i<rows.length;i++){const row=Array.from(new Set(rows[i].map(l=>Math.sign(l)*Math.min(Math.abs(l),279-Math.abs(l))))).sort((a,b)=>a-b);let k=row.join(',');if(seen.has(k))continue;cl.push(row);seen.add(k);ids.push(i+1)}return{cl,ids}};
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
  function explain(c,end){const stop=new Set(c.map(x=>x>>>1)),need=new Set(clauses[end].map(x=>x>>>1)),r=[end+1];for(let i=trail.length-1;i>=0;i--){const v=trail[i]>>>1;if(stop.has(v)||!need.has(v))continue;const h=reason[v];if(h<0)throw Error('open branch in explanation');r.push(h+1);for(const lit of clauses[h])if((lit>>>1)!==v)need.add(lit>>>1)}return r.reverse()}
const hints=[];
const units=[];for(const row of input){const c=row.map(lit),id=add(c);if(!c.length)return {result:20,proof:[[]],conflicts:0,decisions:0};if(c.length===1)units.push([c[0],id]);for(const l of c)value[l>>>1]+=1/c.length}
  phase.fill(1);for(const [u,id]of units)if(!set(u,id))return {result:20,proof:[[]],conflicts:0,decisions:0};
  function finish(result){const answer={result,conflicts,decisions,restarts,propagations};if(result===10){const assignment=Array.from(a);if(!input.every(row=>row.some(l=>assignment[Math.abs(l)-1]===(l>0?1:-1))))throw Error('invalid model');answer.red=assignment.flatMap((v,i)=>v===1?[i]:[])}if(result===20){proof.push([]);answer.proof=proof}return answer}
  while(true){let id=prop();if(id!==-1){conflicts++;since++;const here=limits.length;const end=id;if(here===0){hints.push(explain([],end));const ans=finish(20);ans.hints=hints;return ans}if(conflicts>budget)return finish(0);
    const learned=[-1],cleared=[];let pending=0,pivot=-1,at=trail.length-1;
    do{const c=clauses[id];for(const l of c){const v=l>>>1;if((pivot>=0&&v===(pivot>>>1))||seen[v]||!level[v])continue;seen[v]=1;cleared.push(v);activity(v);if(level[v]===here)pending++;else learned.push(l)}
    while(at>=0&&!seen[trail[at]>>>1])at--;if(at<0)throw Error('missing reason pivot');pivot=trail[at--];seen[pivot>>>1]=0;pending--;id=reason[pivot>>>1];if(pending>0&&id<0)throw Error('decision with unexplained edge');
    }while(pending);for(const v of cleared)seen[v]=0;
    learned[0]=pivot^1;let best=0,idx=1;for(let i=1;i<learned.length;i++){let l=level[learned[i]>>>1];if(l>best){best=l;idx=i}}
    if(learned.length>1){let t=learned[1];learned[1]=learned[idx];learned[idx]=t}if(options.proof!==false){proof.push(learned.map(dim));hints.push(explain(learned,end));}rollback(best);let newId=add(learned);if(!set(learned[0],newId))throw Error('bad asserting literal');inc/=0.95;
  }else if(since>=bound&&limits.length){rollback(0);restarts++;since=0;bound=Math.min(2500,Math.round(bound*1.3))}
  else{let best=-1,score=-1;for(const v of order)if(!a[v]&&value[v]>score){best=v;score=value[v]}if(best<0)return finish(10);limits.push(trail.length);decisions++;set(2*best+phase[best],-1)}}
}

function trim(initial,r){let db=[null,...initial,...r.proof];const begin=initial.length+1,required=new Set([db.length-1]);for(let id=db.length-1;id>=begin;id--)if(required.has(id))for(const h of r.hints[id-begin])if(h>=begin)required.add(h);const steps=[];let count=0;for(let i=0;i<r.proof.length;i++){const id=begin+i;if(!required.has(id))continue;const c=r.proof[i],hs=r.hints[i],v=new Map(c.map(x=>[Math.abs(x),x<0]));for(let j=0;j<hs.length;j++){const clause=db[hs[j]];if(!clause||hs[j]>=id)throw Error('invalid proof reference');let free=0;for(const z of clause){let w=v.get(Math.abs(z));if(w===undefined){if(free)throw Error('many unbound');free=z}else if(w===(z>0))throw Error('satisfied hint')}if(free===0){if(j!==hs.length-1)throw Error('early conflict')}else{if(j===hs.length-1)throw Error('no contradiction');v.set(Math.abs(free),free>0)}count++}steps.push({id,c,h:hs})}if(steps.at(-1).c.length)throw Error('nonempty final');return{retained:steps.length,hints:count,full:r.proof.length,steps}}
function pack(digits,bits){let v=1n; for(let i=digits.length-1;i>=0;--i){if(digits[i]<0||digits[i]>=2**bits)throw Error('out of radix'); v=(v<<BigInt(bits))+BigInt(digits[i]);}return '0x'+v.toString(16)}
function generate(i, dir){
 const x=130+i;const {cl,ids}=fold();const raw=originalRows(), compressed=[...cl,[x+1]];
 const rr=solveCNF(compressed,139,300000);if(rr.result!==20)throw Error('incomplete SAT result');
 const pp=trim(compressed,rr);const alias=new Map(ids.map((rawid,j)=>[1+j,rawid]));alias.set(compressed.length,raw.length+1);
 const proof=[],rows=[],txt=[];const pieces=[],names=[];
 for(const st of pp.steps){
   const h=st.h.map(id=>{if(!alias.has(id))throw Error('reference absent');return alias.get(id)});const nr=raw.length+2+rows.length;
   rows.push('('+pack(st.c.map(l=>2*Math.abs(l)+(l<0?1:0)),9)+','+pack(h,20)+')');alias.set(st.id,nr);
   txt.push(nr+' '+st.c.join(' ')+' 0 '+h.join(' ')+' 0');
 }
 const name='MirrorCase'+i,ns='Green17Bridge.ReflectionCase';
 for(let k=0;k<rows.length;k+=80){let nm='words'+Math.floor(k/80);names.push(nm);pieces.push('private def '+nm+' : Array (Nat × Nat) := #[\n  '+rows.slice(k,k+80).join(',\n  ')+'\n]');}
 const lean='import MirrorPacked\n\nnamespace '+ns+'.C'+i+'\nopen Std.Tactic.BVDecide.LRAT\nset_option maxRecDepth 1000000\nset_option maxHeartbeats 0\nset_option exponentiation.threshold 1000000\n'+pieces.join('\n\n')+'\nprivate def actions : Array IntAction := expand #['+names.join(',')+']\ntheorem checked : (selected '+i+').Unsat := by\n  exact check_sound actions _ (by decide +kernel)\n#print axioms checked\nend '+ns+'.C'+i+'\n';
 fs.mkdirSync(dir,{recursive:true});fs.writeFileSync(path.join(dir,name+'.lean'),lean);
 const lrat=txt.join('\n')+'\n';fs.writeFileSync(path.join(dir,name+'.lrat'),lrat);
 const meta={cell:x,subset:i,originalRows:raw.length+1,steps:pp.retained,positiveHints:pp.hints,conflicts:rr.conflicts,rawLratSHA256:crypto.createHash('sha256').update(lrat).digest('hex'),sourceSHA256:crypto.createHash('sha256').update(lean).digest('hex')};fs.writeFileSync(path.join(dir,name+'.json'),JSON.stringify(meta,null,2)+'\n');console.log(JSON.stringify(meta));}
if(require.main===module){const i=Number(process.argv[2]);if(!Number.isInteger(i)||i<0||i>=9)throw Error('central index must be 0..8');generate(i,process.argv[3]);}

module.exports={solveCNF,trim,pack};
