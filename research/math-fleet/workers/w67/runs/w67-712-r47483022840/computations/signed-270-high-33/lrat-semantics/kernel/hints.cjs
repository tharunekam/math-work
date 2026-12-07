/* Convert a reverse-unit-propagation certificate into ordered LRAT hints.
   Initial and learned clause IDs are one-based. The independent checker below
   replays every hinted clause without watched literals or a SAT solver. */
function toLrat(cnf,proof){
 const n=cnf.variables,val=new Int8Array(n+1),reason=new Int32Array(n+1),pos=new Int32Array(n+1),watch=Array.from({length:2*n+2},()=>[]),trail=[],clauses=[null],actions=[];
 const idx=l=>2*Math.abs(l)+(l<0),truth=l=>(l>0?1:-1)*val[Math.abs(l)];
 function assign(l,r){if(truth(l)!==0)return truth(l)>0;const v=Math.abs(l);val[v]=l>0?1:-1;reason[v]=r;pos[v]=trail.length;trail.push(l);return true;}
 let head=0,conflict=0;
 function insert(xs){
   const c=xs.slice(),id=clauses.length;clauses.push(c);if(conflict)return id;
   let a=-1,b=-1;for(let i=0;i<c.length;i++)if(truth(c[i])>=0){if(a<0)a=i;else{b=i;break;}}
   if(a===-1){conflict=id;return id;}if(b===-1){if(!assign(c[a],id))conflict=id;return id;}
   [c[0],c[a]]=[c[a],c[0]];[c[1],c[b]]=[c[b],c[1]];watch[idx(c[0])].push(id);watch[idx(c[1])].push(id);return id;
 }
 function propagate(){
   while(head<trail.length){let dead=-trail[head++],ws=watch[idx(dead)],j=0;for(let i=0;i<ws.length;i++){const id=ws[i],c=clauses[id];
   if(c[0]===dead)[c[0],c[1]]=[c[1],c[0]];if(c[1]!==dead)throw Error('watch mismatch');if(truth(c[0])>0){ws[j++]=id;continue;}
   let k=2;while(k<c.length&&truth(c[k])<0)k++;if(k<c.length){[c[1],c[k]]=[c[k],c[1]];watch[idx(c[1])].push(id);continue;}
   ws[j++]=id;if(!assign(c[0],id)){while(++i<ws.length)ws[j++]=ws[i];ws.length=j;return id;}}
   ws.length=j;}return 0;
 }
 function hints(finalId,assumptions){
   const seen=new Set(),order=[],pending=[finalId],blocked=new Set(assumptions.map(Math.abs));
   while(pending.length){const id=pending.pop();if(seen.has(id))continue;seen.add(id);
     const c=clauses[id];let pivot=-1;
     if(id!==finalId){for(let l of c)if(truth(l)>0&&reason[Math.abs(l)]===id){pivot=Math.abs(l);break;}if(pivot<0)throw Error('no propagated pivot');}
     if(id!==finalId)order.push([pos[pivot],id]);
     for(let l of c){let v=Math.abs(l);if(v===pivot||blocked.has(v))continue;const parent=reason[v];if(!parent)throw Error('unjustified parent');if(parent!==id)pending.push(parent);}
   }
   order.sort((a,b)=>a[0]-b[0]);return [...order.map(x=>x[1]),finalId];
 }
 for(const c of cnf.clauses)insert(c);if(!conflict)conflict=propagate();
 for(let row of proof){
   if(conflict){actions.push({clause:[],hints:hints(conflict,[])});break;}
   const mark=trail.length;
   const opposed=row.filter(l=>truth(l)>0).sort((a,b)=>pos[Math.abs(a)]-pos[Math.abs(b)]);
   let bad=0;
   if(opposed.length)bad=reason[Math.abs(opposed[0])];
   else{for(let l of row)if(!assign(-l,0))throw Error('tautological proof line');bad=propagate();}
   if(!bad)throw Error('RUP step without conflict');
   actions.push({clause:row.slice(),hints:hints(bad,row)});
   while(trail.length>mark){let v=Math.abs(trail.pop());val[v]=0;reason[v]=0;pos[v]=0;}head=mark;
   if(!row.length)break;insert(row);if(!conflict)conflict=propagate();
 }
 if(!actions.length||actions.at(-1).clause.length)throw Error('missing final contradiction');
 const init=cnf.clauses.length,marked=new Set(),keep=[init+actions.length];
 while(keep.length){const id=keep.pop();if(marked.has(id))continue;marked.add(id);if(id>init)keep.push(...actions[id-init-1].hints);}
 const original=[...marked].filter(i=>i<=init).sort((a,b)=>a-b),used=[...marked].filter(i=>i>init).sort((a,b)=>a-b),renumber=new Map([...original,...used].map((id,i)=>[id,i+1]));
 return {original,actions:used.map(i=>{const a=actions[i-init-1];return {clause:a.clause,hints:a.hints.map(j=>renumber.get(j))};})};
}
function strictHints(cnf,packet){
 const db=[null,...packet.original.map(id=>{if(!Number.isInteger(id)||id<1||id>cnf.clauses.length)throw Error('invalid input ID');return cnf.clauses[id-1];})];
 for(const {clause,hints} of packet.actions){const a=new Map;
   function mark(l){let v=Math.abs(l),b=l>0;if(a.has(v)&&a.get(v)!==b)throw Error('opposite assignment');a.set(v,b);}
   for(let l of clause)mark(-l);
   let terminal=false;for(let k=0;k<hints.length;k++){
     let id=hints[k];if(!Number.isInteger(id)||id<=0||id>=db.length)throw Error('forward hint');let undecided=[];
     for(let l of db[id]){if(!a.has(Math.abs(l)))undecided.push(l);else if(a.get(Math.abs(l))===(l>0))throw Error('hint already satisfied');}
     if(!undecided.length){if(k+1!==hints.length)throw Error('unused hints after conflict');terminal=true;break;}
     if(undecided.length!==1)throw Error('nonunit hint');mark(undecided[0]);
   }
   if(!terminal)throw Error('no hinted contradiction');db.push(clause);
 }
 if(!packet.actions.length||packet.actions.at(-1).clause.length)throw Error('no final empty clause');return true;
}
module.exports={toLrat,strictHints};
