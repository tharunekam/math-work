import {encode16,admissible} from './formula.mjs';
import {solveCNF} from './solve.mjs';
function resolveProof(n,formula,assumptions,proof){
 const cs=[],W=Array.from({length:2*n+2},()=>[]),vals=new Int8Array(n+1),why=new Int32Array(n+1).fill(-1),trail=[],graph=[],base=formula.length+assumptions.length;
 const ix=l=>2*Math.abs(l)+(l<0?1:0),sign=l=>vals[Math.abs(l)]*(l>0?1:-1);let head=0,root=-1;
 function put(l,k){const s=sign(l);if(s)return s>0;vals[Math.abs(l)]=l>0?1:-1;why[Math.abs(l)]=k;trail.push(l);return true}
 function add(raw){const c=raw.slice(),j=cs.length;cs.push(c);let a=0;
 for(let i=0;i<c.length&&a<2;i++)if(sign(c[i])>=0){[c[a],c[i]]=[c[i],c[a]];a++}
 if(c.length>=2){W[ix(c[0])].push(j);W[ix(c[1])].push(j)}
 return a===0||a===1&&!put(c[0],j)?j:-1}
 function prop(){while(head<trail.length){const l=trail[head++],w=W[ix(-l)];let i=0;
 while(i<w.length){const j=w[i],c=cs[j],s=c[0]===-l?0:1,t=1-s;if(c[s]!==-l)throw Error('bad watch');
 if(sign(c[t])>0){i++;continue}let k=2;while(k<c.length&&sign(c[k])<0)k++;if(k===c.length){if(!put(c[t],j))return j;i++;continue}
 const next=c[k];c[k]=c[s];c[s]=next;w[i]=w.at(-1);w.pop();W[ix(next)].push(j)}}return -1}
 for(const c of [...formula,...assumptions.map(l=>[l])]){const j=add(c);if(root<0&&j>=0)root=j}if(root<0)root=prop();
 function explain(j,L){const A=new Set(cs[j]),parents=[j];for(let i=trail.length-1;i>=0;i--){const v=trail[i],k=why[Math.abs(v)];if(k<0||!A.delete(-v))continue;parents.push(k);for(const z of cs[k])if(z!==v){if(A.has(-z))throw Error('resolution tautology');A.add(z)}}
 if([...A].some(z=>!L.includes(z)))throw Error('incorrect resolution deduction');return {parents,extra:L.filter(z=>!A.has(z))}}
 for(const L of proof){if(root>=0){graph.push(explain(root,[]));cs.push([]);break}
 const saved=trail.length;let conflict=-1;for(const l of L){if(!put(-l,-1)){conflict=why[Math.abs(l)];if(conflict<0)throw Error('tautological learn');break}}
 if(conflict<0)conflict=prop();if(conflict<0)throw Error('missing contradiction');graph.push(explain(conflict,L));
 while(trail.length>saved){const v=Math.abs(trail.pop());vals[v]=0;why[v]=-1}head=saved;
 root=add(L);if(root<0)root=prop()}
 if(!graph.length||cs.at(-1).length)throw Error('missing empty clause');
 const keep=new Uint8Array(graph.length),used=new Set;keep[graph.length-1]=1;
 for(let i=graph.length-1;i>=0;i--)if(keep[i])for(const j of graph[i].parents){if(j>=base){if(j>=base+i)throw Error('forward reference');keep[j-base]=1}else if(j>=formula.length)used.add(j-formula.length)}
 const renum=new Int32Array(graph.length),rows=[];for(let i=0;i<graph.length;i++)if(keep[i]){renum[i]=base+rows.length;const g=graph[i];rows.push([g.parents.map(z=>z<base?z:renum[z-base]),g.extra])}
 return {rows,used:[...used].sort((a,b)=>a-b)}
}
function replayResolution(formula,assumptions,rows) {
 const database=formula.concat(assumptions.map(x=>[x]));
 for(const [parents,extra] of rows){if(!parents.length||parents.some(j=>!Number.isInteger(j)||j<0||j>=database.length))throw Error('incorrect parents');
 const A=new Set(database[parents[0]]);
 for(const j of parents.slice(1)){const r=database[j],both=r.filter(v=>A.has(-v));if(both.length!==1)throw Error('incorrect resolution pivot');
 const v=both[0];A.delete(-v);for(const a of r)if(a!==v)A.add(a)}
 for(const a of extra)A.add(a);database.push([...A]);}
 if(!rows.length||database.at(-1).length)throw Error('resolution proof incomplete');
}
function caseProof(j,withReplay=true){
 const C=encode16(),w=admissible()[j],bits=Array.from({length:14},(_,i)=>C.ids.get('o'+[i,i+1,i+2].join(','))),A=bits.map((v,i)=>w>>i&1?v:-v),r=solveCNF(C.vars,C.clauses,A,60000,17+j);
 if(!r.unsat)throw Error('case search did not close');
 const result=resolveProof(C.vars,C.clauses,A,r.proof);
 if(withReplay)replayResolution(C.clauses,A,result.rows);
 return {j,w,mask:result.used.reduce((a,k)=>a|1<<k,0),rows:result.rows};
}
function statistics(r){return {j:r.j,w:r.w,mask:r.mask,size:r.rows.length,parents:r.rows.reduce((s,z)=>s+z[0].length,0),extra:r.rows.reduce((s,z)=>s+z[1].length,0),max:Math.max(...r.rows.map(z=>z[0].length))}}

export {caseProof,resolveProof,replayResolution,statistics};
