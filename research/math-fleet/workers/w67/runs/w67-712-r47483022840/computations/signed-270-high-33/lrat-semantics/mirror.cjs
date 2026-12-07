/* Acceptance mirror for pure RUP actions in Lean 4.33.1's CompactLRATChecker.
   It includes persistent unit clauses and early contradictions. */
function pinnedRup(clauses,actions){
 const db=[null,...clauses.map(c=>[...new Set(c)])],unit=new Map;
 const set=(m,l)=>{const k=Math.abs(l),mask=l>0?1:2;m.set(k,(m.get(k)||0)|mask);return m.get(k)===3;};
 for(const c of clauses)if(c.length===1)set(unit,c[0]);
 const stats={checks:0,persistentUnits:unit.size,precontradiction:0,queuedHints:0,consumedHints:0};
 for(const row of actions){stats.checks++;stats.queuedHints+=row.hints.length;let m=new Map(unit),done=false;
  for(let lit of row.clause)if(set(m,-lit))done=true;
  if(done)stats.precontradiction++;
  for(const id of row.hints){if(done)continue;stats.consumedHints++;const c=db[id];if(!c)throw Error('invalid hint id');
   let saved=0,found=0,both=false;for(let lit of c){const asn=m.get(Math.abs(lit))||0;if(asn===3){both=true;break;}if(asn===(lit>0?2:1))continue;saved=lit;if(++found===2)break;}
   if(both||found===0){done=true;continue;}if(found!==1)throw Error('pinned checker nonunit');set(m,saved);
  }
  if(!done)throw Error('pinned checker did not close step');
  if(!row.clause.length)return {...stats,accepted:true};db.push(row.clause);if(row.clause.length===1)set(unit,row.clause[0]);
 }return {...stats,accepted:false};
}
module.exports=pinnedRup;
