function solve(encoding,source,budgetMs) {
  const deadlineError={},math=Object.create(Math);let deadline=Infinity,calls=0;
  for(const k of Object.getOwnPropertyNames(Math))if(typeof Math[k]==='function'){
    const g=Math[k];Object.defineProperty(math,k,{value:(...args)=>{if((++calls&2047)===0&&Date.now()>=deadline)throw deadlineError;return g(...args);}});
  }
  const create=Function('Math','module','console',source+';return C_MINISAT;')(math,{exports:{}},{log:()=>{},error:()=>{}});
  const C=create();C._createTheSolver();C._ensureVar(encoding.variables);
  const s=C.Runtime.stackSave(),max=encoding.clauses.reduce((m,c)=>Math.max(m,c.length),0),p=C.allocate((max+1)*4,'i32',C.ALLOC_STACK);
  let consistent=true;for(let cs of encoding.clauses){for(let j=0;j<cs.length;j++)C.setValue(p+4*j,cs[j],'i32');C.setValue(p+4*cs.length,0,'i32');if(!C._addClause(p)){consistent=false;break;}}C.Runtime.stackRestore(s);
  const started=Date.now();deadline=started+budgetMs;
  let sat;try{sat=consistent&&!!C._solve();}catch(e){if(e!==deadlineError)throw e;return {status:'UNKNOWN',elapsedMs:Date.now()-started};}
  if(!sat)return {status:'UNSAT',elapsedMs:Date.now()-started};
  const ptr=C._getSolution(),value=v=>C.getValue(ptr+v-1,'i8')===0,truth=l=>l>0?value(l):!value(-l);
  if(encoding.clauses.some(c=>!c.some(truth)))throw Error('Invalid CNF model');
  return {status:'SAT',elapsedMs:Date.now()-started,rows:encoding.arc?.map(r=>r.map(truth)),holes:encoding.holes&&Object.keys(encoding.holes).map(Number).filter(m=>truth(encoding.holes[m]))};
}
module.exports=solve;
