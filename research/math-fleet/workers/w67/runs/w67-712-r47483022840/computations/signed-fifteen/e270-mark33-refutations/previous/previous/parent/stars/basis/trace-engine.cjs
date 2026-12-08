function proofRun(encoding,vendor,budgetMs=60000){
  const records=[];
  const hook=(heap,p,length)=>{
    const lits=Array.from({length},(_,k)=>{const word=heap[(p>>>2)+k];return (word&1?-1:1)*(word>>>1);});
    if(lits.some(v=>v===0||Math.abs(v)>encoding.variables))throw Error('bad learnt literal');
    records.push(lits);
  };
  const tokens=[['Bc(b,e,1,0);','Bc(b,e,0,0);'],['Tb(e,ga,j,B);','Tb(e,ga,j,B);__emit(c,c[j>>2],c[m>>2]);']];
  let instrumented=vendor;
  for(const [pattern,replacement]of tokens){
    if(instrumented.split(pattern).length!==2)throw Error('unexpected vendor program');
    instrumented=instrumented.replace(pattern,replacement);
  }
  const scoped=Function('__emit','module','console','Math',instrumented+';return C_MINISAT;');
  const timed={},math=Object.create(Math);let deadline=Infinity,ticks=0;
  for(const k of Object.getOwnPropertyNames(Math))if(typeof Math[k]==='function'){
    const g=Math[k];Object.defineProperty(math,k,{value:(...xs)=>{if(!(++ticks&2047)&&Date.now()>=deadline)throw timed;return g(...xs);}});
  }
  const C=scoped(hook,{exports:{}},{log:()=>{},error:()=>{}},math)();C._createTheSolver();C._ensureVar(encoding.variables);
  const s=C.Runtime.stackSave(),max=encoding.clauses.reduce((m,c)=>Math.max(m,c.length),0),p=C.allocate((max+1)*4,'i32',C.ALLOC_STACK);
  let ok=true;for(const cs of encoding.clauses){cs.forEach((l,i)=>C.setValue(p+4*i,l,'i32'));C.setValue(p+4*cs.length,0,'i32');if(!C._addClause(p)){ok=false;break;}}C.Runtime.stackRestore(s);
  const start=Date.now();deadline=start+budgetMs;let sat;try{sat=ok&&!!C._solve();}catch(err){if(err!==timed)throw err;return {status:'UNKNOWN',elapsed:Date.now()-start,learned:records.length};}
  if(sat)return {status:'SAT',elapsed:Date.now()-start};records.push([]);return {status:'UNSAT',elapsed:Date.now()-start,proof:records};
}
module.exports=proofRun;
