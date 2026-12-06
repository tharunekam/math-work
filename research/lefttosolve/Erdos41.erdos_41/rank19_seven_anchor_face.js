'use strict';
const seed19 = [0,3,18,26,43,107,161];
const p19 = 1817, q19 = 1944, target19 = 19;

function literalB3(row) {
  const occ = new Set();
  for (let i=0; i<row.length; i++) for (let j=i; j<row.length; j++) {
    for (let k=j; k<row.length; k++) {
      const x=row[i]+row[j]+row[k];
      if (occ.has(x)) return false;
      occ.add(x);
    }
  }
  return true;
}
function faceRoots() {
  const roots = [];
  for (let x=seed19.at(-1)+1; x*q19<=p19*8**3; x++) {
    if (literalB3([...seed19,x])) roots.push(x);
  }
  return roots;
}
function freshFace() {
  return {prefix:seed19,price:[p19,q19],tightRank:18,anchor:5451,
    roots:faceRoots(),completed:0,nodes:0,oneAllowed:0,answers:[],complete:false,
    command:'node rank19_seven_anchor_face.js',
    source:'signed_anchor_minimizers.js; fixed equality anchor inserted before all unknown ranks'};
}
function faceStep(state, anchor) {
  if (state.complete) return;
  const seed=[...seed19,state.roots[state.completed]];
  const r=anchor(target19,p19,q19,seed);
  if (r.anchor!==5451 || r.tight.join(',')!=='18') throw Error('invalid anchor');
  for (const a of r.answers) {
    if(a.length!==19 || !a.every((x,i)=>x*q19<=p19*(i+1)**3 && (!i || x>a[i-1])) || !literalB3(a))
      throw Error('invalid row');
  }
  state.nodes+=r.nodes;
  state.oneAllowed+=r.oneAllowed;
  state.answers.push(...r.answers);
  state.completed++;
  state.complete=state.completed===state.roots.length;
}
if(typeof require!=='undefined' && require.main===module) {
  const fs=require('node:fs'), vm=require('node:vm'), path=require('node:path');
  const engine=fs.readFileSync(path.join(__dirname,'signed_anchor_minimizers.js'),'utf8');
  const ctx={}; vm.runInNewContext(engine,ctx);
  const x=freshFace();
  while(!x.complete) faceStep(x,ctx.anchoredMinimizers);
  console.log(JSON.stringify(x,null,2));
}
