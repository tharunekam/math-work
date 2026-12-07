import {encode16,admissible} from './formula.mjs';
import {solveCNF} from './solve.mjs';
import {resolveProof,replayResolution} from './resolution.mjs';
function restrictCNF(clauses,units){const truth=new Set(units),map=[],out=[];for(let i=0;i<clauses.length;i++){const c=clauses[i];if(c.some(x=>truth.has(x)))continue;map.push(i);out.push(c.filter(x=>!truth.has(-x)))}return{clauses:out,map}}
function deriveOne(db,parents,extra){
 if(!parents.length||parents.some(i=>!Number.isInteger(i)||i<0||i>=db.length))throw Error('out of range');
 const A=new Set(db[parents[0]]);
 for(let i=1;i<parents.length;i++){
  const r=db[parents[i]];let pivot=0;
  for(const k of r)if(A.has(-k)){if(pivot)throw Error('multiple opposite literals');pivot=k}
  if(!pivot)throw Error('no opposite literals');
  A.delete(-pivot);for(const k of r)if(k!==pivot)A.add(k);
 }for(const k of extra)A.add(k);return [...A]
}
function liftCase(C,block,j,w,bits,seed=17+j){
 const A=bits.map((v,i)=>w>>i&1?v:-v),db=[...C.clauses,...block],base=db.length;
 if(block.some(c=>c.every(v=>A.includes(-v))))return null;
 const red=restrictCNF(db,A),r=solveCNF(C.vars,red.clauses,[],100000,seed);
 if(!r.unsat)throw Error('unresolved case '+j);
 const trimmed=resolveProof(C.vars,red.clauses,[],r.proof),lut=[],rows=[];
 for(const [parents,extra] of trimmed.rows){
   const ps=parents.map(v=>v<red.clauses.length?red.map[v]:lut[v-red.clauses.length]);
   let chain=ps;
   while(chain.length>240){const first=chain.slice(0,240),t=deriveOne(db,first,[]);rows.push([first,[]]);db.push(t);chain=[db.length-1,...chain.slice(240)]}
   const t=deriveOne(db,chain,extra);rows.push([chain,extra]);db.push(t);lut.push(db.length-1);
 }
 const clause=db.at(-1).slice().sort((a,b)=>a-b);if(clause.some(v=>!A.includes(-v)))throw Error('unsound lift');
 return{j,w,clause,rows,conflicts:r.conflicts,base};
}
function finish(C,block){const b=[...C.clauses,...block],s=solveCNF(C.vars,b,[],100000,303);if(!s.unsat)throw Error('final formula did not close');
 const z=resolveProof(C.vars,b,[],s.proof);replayResolution(b,[],z.rows);return{j:-1,w:0,clause:[],rows:z.rows,conflicts:s.conflicts,base:b.length}}
function pack(rows){const b=[];function word(x){if(!Number.isInteger(x)||x<0||x>65535)throw Error('word limit');b.push(x&255,x>>8)}
 for(const [parents,extra] of rows){if(parents.length>255||extra.length>255)throw Error('count limit');b.push(parents.length,extra.length);for(const i of parents)word(i+1);for(const v of extra)word(2*Math.abs(v)+(v<0?1:0))}
 return Uint8Array.from(b)}

export {restrictCNF,deriveOne,liftCase,finish,pack};
