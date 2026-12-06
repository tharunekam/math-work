import {readFileSync} from 'node:fs';
import {createHash} from 'node:crypto';
import {spawnSync} from 'node:child_process';
const hash=s=>createHash('sha256').update(s).digest('hex');
const base=readFileSync(process.argv[2]||new URL('./verify-b2-local-packing.mjs',import.meta.url),'utf8');
if(hash(base)!=='a3d671b2192854107b3c6fef37ec7b2c573d4b3b3b054af40a1a4dcb902946b6')throw Error('base hash');
const patch=String.raw`// Coherent large-chart refinement, independently using all 4-subsets of 27 labels.
const add=(a,b)=>3*mod(P[a][0]+P[b][0])+mod(P[a][1]+P[b][1]);
const neg=a=>3*mod(-P[a][0])+mod(-P[a][1]);
const repr=shapes.R.slice(0,2).map(tris=>tris[0]);
for(let c=0;c<2;c++){
 const all=new Set();for(const a of range(9))for(const s of [1,-1])all.add(repr[c].map(x=>add(s===1?x:neg(x),a)).sort((a,b)=>a-b).join(','));
 if(all.size!==18||shapes.R[c].some(r=>!all.has(r.join(','))))throw Error('triangle normalization');
}
const pattern=repr.map(R=>{
 const out=[];for(const S of comb(range(27),4)){
  if(new Set(S.map(s=>s%9)).size!==4||S.filter(s=>R.includes(s%9)).length!==3)continue;
  const cells=range(3).map(d=>S.filter(s=>Math.floor(s/9)===d).map(s=>s%9));
  if(cells.some(s=>s.length>2||s.length===2&&dir(...s)<2))continue;
  if([...cart(cells)].some(([a,b,c])=>[0,1,2,3,6].includes(add(add(a,b),c))))continue;
  out.push(cells);
 }return out;
});
if(pattern.some(p=>p.length!==48))throw Error('pattern count');
const exactCache=new Map(), coherentCache=new Map();
function exactCell(S,R,w,rows){let key=JSON.stringify([S,R,w,rows]);if(exactCache.has(key))return exactCache.get(key);
 if(!S.length&&w)return [];
 const opts=rows.map(([typ,c])=>(typ==='R'?[R]:shapes[typ][c]).filter(A=>{
  const n=A.filter(p=>S.includes(p)).length;return typ==='J'?n<=1:typ==='E'?n===2&&S.includes(A[0]):true;
 }));
 const out=new Map();for(const blocks of cart(opts)){
  const non=blocks.flat().filter(p=>!S.includes(p));if(new Set(non).size!==non.length)continue;
  const inc=S.map(p=>blocks.flat().filter(x=>x===p).length);
  if(inc.reduce((a,d)=>a+Math.max(0,Math.ceil((d-1)/3)),0)>w)continue;
  const v=blocks.map(b=>b.filter(x=>S.includes(x)).length);out.set(v.join(','),v);
 }
 const r=[...out.values()];exactCache.set(key,r);return r;
}
const looseChart=chart;
chart=function(large,j,w,rows){if(!large)return looseChart(large,j,w,rows);
 const key=JSON.stringify([j,w,rows]);if(coherentCache.has(key))return coherentCache.get(key);
 const c=rows[0].find(x=>x[1]==='R')[2],R=repr[c],out=new Map();
 for(const S of pattern[c]){
  const vals=rows.map((r,d)=>exactCell(S[d],R,w[d],r.map(z=>z.slice(1))));
  for(const cs of cart(vals)){
   const a=[0,0,0,0,0];cs.forEach((v,d)=>v.forEach((x,i)=>a[rows[d][i][0]]+=x));
   if(a[4]!==3)throw Error('rank-one incidence');out.set(a.slice(0,4).join(','),a.slice(0,4));
  }
 }
 const r=[...out.values()];coherentCache.set(key,r);return r;
};
`;
const marker='const profiles=';
if(base.split(marker).length!==2)throw Error('insertion point');
const src=base.replace(marker,patch+marker).replaceAll('[286,1208]','[218,976]');
if(hash(src)!=='9c6f8e130db90c4039dbad9cb7221305a6b22184607ab9aa8bde02eb1c3c4e7f')throw Error('generated hash');
const run=spawnSync(process.execPath,['--input-type=module'],{input:src,stdio:['pipe','inherit','inherit']});
if(run.error)throw run.error;
if(run.status!==0)process.exit(run.status??1);
