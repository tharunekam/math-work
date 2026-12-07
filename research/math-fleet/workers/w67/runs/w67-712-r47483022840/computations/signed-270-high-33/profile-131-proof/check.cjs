/* Independent reverse unit propagation verifier. Every accepted final empty clause
   is implied by the original CNF. No SAT-engine data is used by this checker. */
function verifyRup(cnf,proof){
  const n=cnf.variables,val=new Int8Array(n+1),watch=Array.from({length:2*n+2},()=>[]),trail=[];
  const idx=l=>2*Math.abs(l)+(l<0),truth=l=>(l>0?1:-1)*val[Math.abs(l)];
  const set=l=>{const t=truth(l);if(t)return t>0;val[Math.abs(l)]=l>0?1:-1;trail.push(l);return true;};
  let head=0,contradiction=false;
  function insert(cs){
    const c=cs.slice();if(c.some(l=>!Number.isInteger(l)||!l||Math.abs(l)>n))throw Error('bad literal');
    let a=-1,b=-1;for(let i=0;i<c.length;i++)if(truth(c[i])>=0){if(a===-1)a=i;else{b=i;break;}}
    if(a<0){contradiction=true;return;}
    if(b<0){if(!set(c[a]))contradiction=true;return;}
    [c[0],c[a]]=[c[a],c[0]];[c[1],c[b]]=[c[b],c[1]];
    watch[idx(c[0])].push(c);watch[idx(c[1])].push(c);
  }
  function prop(){
    while(head<trail.length){const dead=-trail[head++],ws=watch[idx(dead)];let j=0;
      for(let i=0;i<ws.length;i++){const c=ws[i];if(c[0]===dead)[c[0],c[1]]=[c[1],c[0]];
        if(c[1]!==dead)throw Error('stale watch');
        if(truth(c[0])>0){ws[j++]=c;continue;}let k=2;
        while(k<c.length&&truth(c[k])<0)k++;
        if(k<c.length){[c[1],c[k]]=[c[k],c[1]];watch[idx(c[1])].push(c);continue;}
        ws[j++]=c;if(!set(c[0])){while(++i<ws.length)ws[j++]=ws[i];ws.length=j;return false;}
      }ws.length=j;
    }return true;
  }
  for(let c of cnf.clauses)insert(c);
  if(!contradiction&&!prop())contradiction=true;
  if(!Array.isArray(proof)||!proof.length||proof.at(-1).length)throw Error('missing final empty clause');
  for(let i=0;i<proof.length;i++){
    if(contradiction)return {verified:true,used:i,baseAssignments:trail.length};
    const c=proof[i],mark=trail.length;
    if(c.some(l=>!Number.isInteger(l)||!l||Math.abs(l)>n))throw Error('invalid proof literal');
    let ok=true;for(let l of c)if(!set(-l)){ok=false;break;}
    if(ok&&prop())throw Error('lemma at line '+i+' is not RUP: '+c.join(','));
    while(trail.length>mark)val[Math.abs(trail.pop())]=0;head=mark;
    insert(c);if(!contradiction&&!prop())contradiction=true;
  }
  if(!contradiction)throw Error('failed to derive contradiction');
  return {verified:true,used:proof.length,baseAssignments:trail.length};
}
module.exports=verifyRup;
