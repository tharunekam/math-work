import fs from 'node:fs';
import assert from 'node:assert/strict';
const here=new URL('.',import.meta.url);
const read=name=>fs.readFileSync(new URL(name,here),'utf8');
const inputs=JSON.parse(read('catalogues.json'));
function doublePasch(pack,chosen){
 const {cat,section,opt,des}=pack,n=133,k=r=>r.slice().sort((a,b)=>a-b).join(','),rules=cat.map(()=>[]),trade=[];
 for(const s of des){const h=cat.findIndex(q=>s.every(x=>q.includes(x)));if(h>=0)rules[h].push(s);}
 for(let z=0;z<opt.length;z++){const B=[...opt[z].B,chosen[z]],p=Array.from({length:4},()=>Array(4));for(let i=0;i<4;i++)for(let j=0;j<i;j++)p[i][j]=p[j][i]=cat[B[i]].find(x=>cat[B[j]].includes(x));
 const old=B.map((_,i)=>p[i].filter(x=>x!==undefined)),news=[];for(let i=0;i<4;i++)for(let j=0;j<i;j++)for(let k=0;k<j;k++)news.push([p[i][j],p[j][k],p[k][i]]);
 if(new Set(old.flat()).size!==6||!news.some(t=>k(t)===k([opt[z].a,opt[z].b,opt[z].c])))throw Error('tetrahedron');
 B.forEach((h,i)=>rules[h].push(old[i]));trade.push({B,old,news});}
 const pairs=Array.from({length:12},()=>new Int16Array(12).fill(-1));let e=0;for(let a=0;a<12;a++)for(let b=0;b<a;b++)if((a>>1)!==(b>>1))pairs[a][b]=pairs[b][a]=e++;
 const tri=[],masks=[],by=Array.from({length:e},()=>[]),lidx=new Map,bits=Array.from({length:e},(_,i)=>1n<<BigInt(i));for(let i=0;i<12;i++)for(let j=i+1;j<12;j++)for(let l=j+1;l<12;l++)if(new Set([i>>1,j>>1,l>>1]).size===3){const v=[i,j,l],es=[pairs[i][j],pairs[i][l],pairs[j][l]],id=tri.length;tri.push(v);lidx.set(k(v),id);masks.push(es.reduce((m,h)=>m|bits[h],0n));es.forEach(h=>by[h].push(id));}
 function complete(rest){if(!rest)return[];let sel=null;for(let i=0;i<e;i++)if(rest&bits[i]){const l=by[i].filter(j=>(rest&masks[j])===masks[j]);if(!l.length)return null;if(!sel||l.length<sel.length)sel=l;}for(const j of sel){const more=complete(rest^masks[j]);if(more)return[j,...more];}return null;}
 const memo=new Map,lines=new Map;for(let i=1;i<=66;i++){const r=[0,2*i-1,2*i];lines.set(k(r),r);}
 for(let h=0;h<cat.length;h++){const dirs=cat[h].slice().sort((a,b)=>a-b),want=rules[h].flatMap(q=>[0,1].map(s=>q.map(y=>2*dirs.indexOf(y)+s))),wk=want.map(k).sort().join(';');let selection=memo.get(wk);
 if(!selection){const chosen=[],rest0=(1n<<BigInt(e))-1n;let rest=rest0;for(const v of want){const j=lidx.get(k(v));if(j===undefined||(rest&masks[j])!==masks[j])return null;rest^=masks[j];chosen.push(j);}const more=complete(rest);if(!more)return null;selection=[...chosen,...more];memo.set(wk,selection);}
 for(const j of selection){const r=tri[j].map(i=>2*dirs[i>>1]-1+(i%2));if(lines.has(k(r)))throw Error('base duplicate');lines.set(k(r),r);}}
 if(lines.size!==2926)throw Error('incomplete base');for(const T of trade)for(const s of[0,1]){for(const q of T.old){const r=q.map(x=>2*x-1+s);if(!lines.delete(k(r)))throw Error('trade absent');}for(const q of T.news){const r=q.map(x=>2*x-1+s);if(lines.has(k(r)))throw Error('duplicate new');lines.set(k(r),r);}}
 const table=Array.from({length:n},(_,i)=>Int16Array.from({length:n},(_,j)=>i===j?i:-1));for(const q of lines.values())for(let i=0;i<3;i++)for(let j=0;j<i;j++){if(table[q[i]][q[j]]>=0)throw Error('repeated pair');table[q[i]][q[j]]=table[q[j]][q[i]]=q[3-i-j];}if(table.some(v=>v.includes(-1)))throw Error('missing');
 const index=new Map;for(const L of lines.values()){const seen=new Uint8Array(n);L.forEach(x=>seen[x]=1);for(let x=0;x<n;x++)if(!seen[x]){const v=[x];seen[x]=1;for(let i=0;i<v.length;i++)for(const a of L){const y=table[a][v[i]];if(!seen[y]){seen[y]=1;v.push(y);}}if(v.length===10){const P=[...L,...v],s=new Set(P);if(P.every(a=>P.every(b=>s.has(table[a][b]))))index.set(k(P),P.slice().sort((a,b)=>a-b));}}}
 const all=[...index.values()],rooted=all.filter(q=>q.includes(0)).length,ext=all.filter(q=>!q.includes(0));for(const s of[0,1])if(!index.has(k(section.map(x=>2*x-1+s))))throw Error('section');return{lines:[...lines.values()].map(r=>r.slice().sort((a,b)=>a-b)).sort((x,y)=>x[0]-y[0]||x[1]-y[1]||x[2]-y[2]),planes:all,rooted,exterior:ext,trade};
}
for (const p of inputs) {
 const a=doublePasch(p,p.chosen);
 const data=a.lines.map(x=>x.join(' ')).join('\n')+'\n';
 assert.equal(data,read(`lines-${p.catalogueNumber}.txt`));
 console.log(JSON.stringify({catalogue:p.catalogueNumber,lines:a.lines.length,closed:a.planes.length,rooted:a.rooted,trade:a.trade}));
}
