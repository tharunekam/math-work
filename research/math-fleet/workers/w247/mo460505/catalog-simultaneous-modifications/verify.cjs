'use strict';

function parseDesignCatalog(raw) {
 const designs=[];for(const m of raw.matchAll(/blocks := \[([\s\S]*?)\s*\],\s*\w+\s*:=/g))designs.push([...m[1].matchAll(/\[\s*(\d+(?:\s*,\s*\d+){5})\s*\]/g)].map(v=>v[1].split(',').map(Number)));
 const groups=[];for(const m of raw.matchAll(/autGroup := Group\( \[ ([\s\S]*?) \] \)/g)){
  const id=Array.from({length:67},(_,i)=>i),gens=m[1].split(/,\s*\n\s*(?=\()/).map(s=>{const f=id.slice();for(const z of s.matchAll(/\(([^()]*)\)/g)){const c=z[1].split(',').map(Number);for(let i=0;i<c.length;i++)f[c[i]]=c[(i+1)%c.length];}return f;});
  const G=[id],seen=new Set([id.join(',')]);for(let j=0;j<G.length;j++)for(const g of gens){const h=G[j].map(x=>g[x]),k=h.join(',');if(!seen.has(k)){seen.add(k);G.push(h);}}
  if(G.length!==39)throw Error('catalog group must have order 39');groups.push(G);
 }
 if(designs.length!==3||groups.length!==3)throw Error('expected three catalog records');for(const D of designs){const pairs=new Set();if(D.length!==143)throw Error('incorrect block count');for(const B of D){if(B.length!==6||B.some((p,i)=>p<1||p>66||(i&&p<=B[i-1])))throw Error('invalid block');for(let j=1;j<6;j++)for(let i=0;i<j;i++)pairs.add(67*B[j]+B[i]);}if(pairs.size!==2145)throw Error('invalid pair incidence');}
 return {designs,groups};
}

function centerFamilies(D,G,k,disjoint) {
 const idx=new Map(D.map((r,i)=>[r.join(','),i])),act=G.map(f=>D.map(B=>{const i=idx.get(B.map(x=>f[x]).sort((a,b)=>a-b).join(','));if(i===undefined)throw Error('permutation is not an automorphism');return i;})),seen=new Set(),out=[],selection=[],used=new Uint8Array(67);
 function visit(start){if(selection.length===k){if(!seen.has(selection.join(','))){let n=0;for(const f of act){const K=selection.map(i=>f[i]).sort((a,b)=>a-b).join(',');if(!seen.has(K)){n++;seen.add(K);}}out.push([selection.slice(),n]);}return;}
  for(let i=start;i+k-selection.length<=143;i++)if(!disjoint||D[i].every(v=>!used[v])){for(const v of D[i])used[v]++;selection.push(i);visit(i+1);selection.pop();for(const v of D[i])used[v]--;}
 }visit(0);return out;
}

function familyData(D,C){
 const count=new Uint8Array(67);for(const c of C)for(const v of D[c])count[v]++;
 const groups=C.map(c=>D[c].filter(v=>count[v]===1)),floating=new Set(groups.flat()),O=Array.from({length:66},(_,i)=>i+1).filter(v=>!floating.has(v)),rowSignatures=D.map(B=>B.filter(x=>!floating.has(x)).join('.')+'|'+groups.map(Z=>B.some(q=>Z.includes(q))?'1':'0').join(''));
 return {groups,floating,O,rowSignatures};
}

function localResolutions(D,C,k,context) {
 const {groups,floating,O}=context,L=groups[k],full=D[C[k]],other=groups.filter((_,j)=>j!==k),outside=O.filter(x=>!full.includes(x)),foot=[],tags=[],ids=[],orig=[],by=Array.from({length:67},()=>[]);
 if(!L.length)return {parts:[[]],orig:[],classes:0};
 for(let r=0;r<D.length;r++){if(r===C[k])continue;const B=D[r],v=L.findIndex(x=>B.includes(x));if(v<0)continue;const p=B.filter(x=>!floating.has(x));if(p.some(x=>full.includes(x)))throw Error('unexpected center intersection');for(const y of p)by[y].push(foot.length);foot.push(p);tags.push(other.map(G=>B.some(x=>G.includes(x))?1:0));ids.push(r);orig.push(v);}
 if(foot.length!==12*L.length)throw Error('wrong local row count');
 const chosen=[],classes=[],used=new Uint8Array(67),progress=new Uint8Array(other.length),zero=foot.flatMap((r,i)=>r.length?[]:[i]);let explored=0;
 const possible=j=>tags[j].every((t,g)=>progress[g]+t<=other[g].length&&progress[g]+t+11-chosen.length>=other[g].length);
 function take(i){chosen.push(i);for(const x of foot[i])used[x]=1;for(let j=0;j<other.length;j++)progress[j]+=tags[i][j];}
 function undo(i){for(let j=0;j<other.length;j++)progress[j]-=tags[i][j];for(const x of foot[i])used[x]=0;chosen.pop();}
 function finish(){if(progress.every((v,j)=>v===other[j].length))classes.push(chosen.slice().sort((a,b)=>a-b));}
 function emptyTail(i){if(chosen.length===12){finish();return;}for(let j=i;j+12-chosen.length<=zero.length;j++){const t=zero[j];if(possible(t)){take(t);emptyTail(j+1);undo(t);}}}
 function fill(){explored++;if(chosen.length===12){if(outside.every(x=>used[x]))finish();return;}let smallest=null;for(const v of outside)if(!used[v]){const options=by[v].filter(i=>foot[i].every(x=>!used[x])&&possible(i));if(!options.length)return;if(!smallest||options.length<smallest.length)smallest=options;}if(!smallest){emptyTail(0);return;}for(const t of smallest){take(t);fill();undo(t);}}
 fill();
 const cby=Array.from({length:foot.length},()=>[]);for(const [j,B] of classes.entries())for(const i of B)cby[i].push(j);
 const cover=new Uint8Array(foot.length),part=[],parts=[];
 function resolve(){if(part.length===L.length){parts.push(part.map(j=>classes[j].map(i=>ids[i])));return;}let best=null;for(let i=0;i<foot.length;i++)if(!cover[i]){const opts=cby[i].filter(j=>classes[j].every(x=>!cover[x]));if(!opts.length)return;if(!best||opts.length<best.length)best=opts;}for(const j of best){part.push(j);for(const x of classes[j])cover[x]=1;resolve();for(const x of classes[j])cover[x]=0;part.pop();}}
 resolve();if(!parts.length)throw Error('missing original resolution');return {parts,orig:orig.map((v,i)=>[ids[i],v]),classes:classes.length,explored};
}

function profileCount(sol,data){
 const signature=P=>P.map(g=>g.map(i=>data.rowSignatures[i]).sort().join(';')).sort().join('/');return new Set(sol.parts.map(signature)).size;
}

function jointResolutions(D,C,context,locals) {
 const {groups,floating}=context,opts=locals.map(sol=>sol.parts.map(P=>{const f=new Int8Array(143).fill(-1);P.forEach((S,i)=>S.forEach(z=>f[z]=i));return f;})),original=locals.map(x=>{const s=new Int8Array(143).fill(-1);for(const [i,v] of x.orig)s[i]=v;return s;}),active=new Int16Array(C.length).fill(-1);
 const old=new Set(D.map(B=>B.join(',')));let total=0,verified=0,nodes=0;
 function compatible(i,a,j,b){const s=new Uint8Array(36);let n=0;for(let t=0;t<143;t++)if(a[t]>=0&&b[t]>=0){const h=6*a[t]+b[t];if(s[h])return false;s[h]=1;n++;}return n===groups[i].length*groups[j].length;}
 function validate(){
  const maps=opts.map((a,i)=>{const g=groups[i].length,ct=Array.from({length:g},()=>new Uint8Array(g)),chosen=opts[i][active[i]];
   for(let j=0;j<143;j++)if(chosen[j]>=0)ct[chosen[j]][original[i][j]]++;
   let best=-1,winner=null;const s=[],used=new Uint8Array(g);function perm(score){if(s.length===g){if(score>best){best=score;winner=s.slice();}return;}const h=s.length;for(let t=0;t<g;t++)if(!used[t]){used[t]=1;s.push(t);perm(score+ct[h][t]);s.pop();used[t]=0;}}perm(0);return winner;
  });
  const rows=new Set();for(let j=0;j<143;j++){if(C.includes(j)){rows.add(D[j].join(','));continue;}const B=D[j].filter(x=>!floating.has(x));for(let i=0;i<C.length;i++){const a=opts[i][active[i]][j];if(a>=0)B.push(groups[i][maps[i][a]]);}rows.add(B.sort((x,y)=>x-y).join(','));}
  if(rows.size!==143||![...rows].every(b=>old.has(b)))throw Error('a different block set survived the reconstructed point permutation');verified++;
 }
 function search(depth){nodes++;if(depth===C.length){total++;validate();return;}
  let next=-1,choices=null;for(let i=0;i<C.length;i++)if(active[i]<0){let list=[];for(let h=0;h<opts[i].length;h++){let ok=true;for(let j=0;j<C.length;j++)if(active[j]>=0&&!compatible(i,opts[i][h],j,opts[j][active[j]])){ok=false;break;}if(ok)list.push(h);}
   if(!list.length)return;if(!choices||list.length<choices.length){next=i;choices=list;}}
  for(const h of choices){active[next]=h;search(depth+1);active[next]=-1;}
 }search(0);if(!total||total!==verified)throw Error('failed to certify joint assignments');return {assignments:total,verified,nodes};
}

function checkFamilySize(D,G,index,k){
 const disjoint=k>=4,cs=centerFamilies(D,G,k,disjoint),r={design:index,size:k,disjoint,orbits:cs.length,families:cs.reduce((x,b)=>x+b[1],0),forced:0,coupled:[]};
 for(const [C,n] of cs){const data=familyData(D,C),sol=[];let forced=false;for(let j=0;j<k;j++){if(data.groups[j].length<=1){forced=true;break;}let q=localResolutions(D,C,j,data);if(profileCount(q,data)===1){forced=true;break;}sol.push(q);}
  if(forced){r.forced++;continue;}const z=jointResolutions(D,C,data,sol);r.coupled.push({centers:C,orbitSize:n,assignments:z.assignments,verified:z.verified});}
 return r;
}

const fs=require('node:fs'),crypto=require('node:crypto');
const {designs,groups}=parseDesignCatalog(fs.readFileSync(process.argv[2],'utf8'));
const expected=['6e6dca55679326d3fa36140ab11e56eb811131e0','d983496ef757f050349190f1b3903d3a9d68f8f8','cbbf03dd4f00aa0fb2c094296ad400922b66f5b2'];
for(let i=0;i<3;i++){const s=JSON.stringify(designs[i]);if(crypto.createHash('sha1').update('blob '+Buffer.byteLength(s)+String.fromCharCode(0)+s).digest('hex')!==expected[i])throw Error('unexpected catalog block table');}
const di=process.argv[3]?Number(process.argv[3]):null,si=process.argv[4]?Number(process.argv[4]):null;
if(di!==null&&(!Number.isInteger(di)||di<1||di>3)||si!==null&&(!Number.isInteger(si)||si<1||si>9))throw Error('design must be 1..3, family size 1..9');
for(let k=1;k<=9;k++)for(let i=0;i<3;i++)if((di===null||di===i+1)&&(si===null||si===k))console.log(JSON.stringify(checkFamilySize(designs[i],groups[i],i+1,k)));
