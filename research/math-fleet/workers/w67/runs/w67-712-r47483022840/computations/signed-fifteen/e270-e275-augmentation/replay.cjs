const fs=require('node:fs'),path=require('node:path'),R=__dirname,read=f=>fs.readFileSync(path.join(R,f),'utf8'),S=require('./domains.cjs')(15),dfs=require('./row-search.cjs'),conf=require('./conflict.cjs'),direct=require('./direct-domains.cjs'),hi=require('./four-high.cjs')();
const source=read('ordinary275.txt').trim().split('\n'),receipt=JSON.parse(read('receipt.json')),ctrl=JSON.parse(read('control.json'));
function same(a,b){if(JSON.stringify(a)!==JSON.stringify(b))throw Error('mismatch');}
function verifyPhysical(word,ans,B){let rows=ans.witness.rows,d=rows.map(m=>S.pc[m]);same(d.slice().sort((a,b)=>a-b),[4,...Array(10).fill(5),6,6,6,6]);let forks=0,lost=0,p=0;
 for(let x=0;x<15;x++)for(let y=x+1;y<15;y++){if((rows[x]>>y&1)&&(rows[y]>>x&1))throw Error('opposite');for(let z=y+1;z<15;z++){const t=[x,y,z],f=t.some(i=>t.every(j=>i===j||(rows[i]>>j&1)));forks+=+f;lost+=(word[p++]==='1'&&f)?1:0;}}
 if(forks!==166||lost!==ans.witness.lost||lost>B)throw Error('physical check');
}
for(const w of [ctrl.word,...source]){if(!/^[01]{455}$/.test(w))throw Error('word');const b=w===ctrl.word?0:5,one=S.prepare(w,b),two=direct(w,b);for(let i=0;i<15;i++)for(let d=0;d<3;d++)for(let c=0;c<=b;c++)same(one[i][d][c].slice().sort((a,b)=>a-b),two[i][d][c].slice().sort((a,b)=>a-b));}
for(const [i,w] of source.entries()){
 if(w.split('1').length-1!==275)throw Error('weight');const D=S.prepare(w,5),a=hi.choice(hi.domains(w,5),5),t=S.tournament(D,5);if(!!a.rows!==!!t.rows)throw Error('high flags');const u=a.rows?dfs(D,5):{status:'UNSAT-FOUR-HIGH'};const h=conf(D,5);same(u.status,receipt.primary[i].status);same(u.nodes??0,receipt.primary[i].nodes??0);same(h,receipt.conflict[i]);if(!h||h.status!=='UNSAT')throw Error('profile');}
for(const alg of [D=>dfs(D,0),D=>conf(D,0)]){const x=alg(S.prepare(ctrl.word,0));if(x.status!=='SAT')throw Error('control');verifyPhysical(ctrl.word,x,0);}
console.log(JSON.stringify({parents:source.length,primaryFullNodes:receipt.primary.reduce((s,r)=>s+(r.nodes??0),0),independentConflictNodes:receipt.conflict.reduce((s,r)=>s+r.nodes,0),positiveControls:2}));
