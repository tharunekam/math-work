import {readFileSync} from 'node:fs';
import {dirname,join} from 'node:path';
import {fileURLToPath,pathToFileURL} from 'node:url';
import {inflateSync} from 'node:zlib';
import {createHash} from 'node:crypto';
import {sampleNativeData} from './native-1553-marked-physical/verify-coordinate-28-point.mjs';
import {rebuildScopedNativeTables} from './rebuild-scoped-native-tables.mjs';
export function replayNonnativeQuotient(g,record,wholeBasis,native,allowed19,possible,fragments) {
 const N=2187,pg=Array.from({length:N},(_,i)=>i).filter(i=>i&&g.rep[i]===i),fixed=g.hosts[0],I=new Set(record.forbidden_to_nonnative),outside=pg.filter(p=>!I.has(p)),need=g.initial.map(m=>new Set([...m.axes,m.hole]));
 for(const[d,t]of fixed.cells)if(t)need[fixed.support].add(d);
 function check(b,msg){if(!b)throw Error(msg);}
 check(I.size===149&&need.every(s=>[...s].every(p=>I.has(p))),'missing forbidden points');
 function vec(B){const V=new Set([0]);for(const b of B){const before=[...V];for(const a of before){V.add(g.add(a,b));V.add(g.sub(a,b));}}
  check(V.size===27,'dependent host basis');return V;}
 const C=new Uint16Array(N),packedGroups=[],individualAllowed=[];let signChecks=0,cosetsTested=0;
 const allTables=new Map;
 for(const H of record.certified_generators){
   const V=vec(H.basis),Q=new Map(H.cells),short=[],sums=new Set;
   check(Q.size===13&&H.space.length===13&&new Set(H.space).size===13&&H.space.every(x=>V.has(x)&&g.rep[x]===x&&Q.has(x)&&!I.has(x)),'bad nonnative projective support');
   for(const [d,t]of Q){const i=d*N+t;check(possible[i>>3]&(1<<(i&7)),'unavailable signed label');if(!t){short.push(d);continue;}
    const a=[d,g.rep[g.add(d,t)],g.rep[g.sub(d,t)]];check(new Set(a).size===3&&a.every(v=>Q.get(v)===t)&&Q.get(g.rep[t])>0,'invalid signed support');sums.add(t);
   }
   check(short.length===4&&sums.size===3,'wrong local signed counts');
   for(let i=0;i<short.length;i++)for(let j=0;j<i;j++)check(!short.includes(g.rep[g.add(short[i],short[j])])&&!short.includes(g.rep[g.sub(short[i],short[j])]),'local short cap fails');
   const A=H.space.filter(p=>fixed.space.includes(p));check(A.length<=1&&A.every(p=>short.includes(p)&&fixed.short.includes(p)),'fixed host conflict');
   C.fill(65535);let n=0;for(let p=0;p<N;p++)if(C[p]===65535){for(const t of V)C[g.add(p,t)]=n;n++;}
   check(n===81,'improper cosets');const stamp=new Int16Array(81).fill(-1),first=new Int16Array(81),second=new Int16Array(81);
   for(let f=0;f<fragments.length;f++){for(const p of fragments[f]){const u=C[p];if(stamp[u]!==f){stamp[u]=f;first[u]=p;second[u]=-1;}else if(second[u]<0)second[u]=p;else{
    check(Q.get(g.rep[g.sub(first[u],second[u])])===g.add(first[u],g.add(second[u],p)),'literal nonvector coset clash');signChecks++;
   }}cosetsTested++;}
   packedGroups.push(new Set(H.space));allTables.set(H.rref,H);
 }
 function rank(rows,columns){const A=rows.map(r=>Uint8Array.from(columns,p=>+r.has(p))),m=A.length,n=columns.length;let z=0;
   for(let j=0;j<n&&z<m;j++){let i=z;while(i<m&&!A[i][j])i++;if(i===m)continue;[A[z],A[i]]=[A[i],A[z]];const p=A[z];
     if(p[j]===2)for(let k=j;k<n;k++)p[k]=2*p[k]%3;
     for(let f=z+1;f<m;f++){const a=A[f][j];if(!a)continue;const row=A[f];for(let k=j;k<n;k++)row[k]=(row[k]+(3-a)*p[k])%3;}z++;
   }return z;
 }
 const projectionRank=rank(wholeBasis.map(B=>new Set([...vec(B)].map(x=>g.rep[x]))),[...I]);
 const exactRank=rank(packedGroups,outside);check(projectionRank===149&&exactRank===755,'linear ranks differ');
 let count=0;for(let s=0;s<36;s++){let n=0;for(const H of native[s]){
  if(s===19&&!allowed19.has(H.id))continue;
  if(!H.cells.every(([d,t])=>{const k=d*N+t;return possible[k>>3]&(1<<(k&7));}))continue;
  const pts=H.space.filter(v=>I.has(v));check(pts.length===need[s].size&&pts.every(v=>need[s].has(v)),'native restriction differs');n++;
 }check(n===record.native_candidates_checked_by_support[s][2]&&n>0,'native scope count');individualAllowed.push(n);count+=n;}
 const total=new Uint16Array(N);check(record.canonical_one_per_support.length===36,'one native per support');
 for(const H of record.canonical_one_per_support){const row=native[H.support].find(r=>r.id===H.id);check(row&&JSON.stringify(row.cells)===JSON.stringify(H.cells),'wrong selected native signed ref');for(const p of H.space)total[p]++;}
 for(const[k,w]of record.explicit_nonnative_coefficients){check(w===1||w===2,'bad field coefficient');const H=allTables.get(k);check(H,'nonbasis coefficient');for(const p of H.space)total[p]+=w;}
 check(pg.every(v=>total[v]%3===1),'physical signed witness does not fill every residue');
 return {full_incidence_rank:904,fixed_point_projection_rank:projectionRank,independently_admissible_nonnative_columns:packedGroups.length,nonnative_rank:exactRank,
  actual_nonnative_fragment_pair_checks:cosetsTested,checked_signed_coset_triples:signChecks,projective_targets_checked:pg.length,one_per_support_domains:individualAllowed,native_candidates_checked:count,
  explicit_native_choices:36,explicit_nonnative_terms:record.explicit_nonnative_coefficients.length};
}

if(process.argv[1]&&import.meta.url===pathToFileURL(process.argv[1]).href){
 const root=dirname(fileURLToPath(import.meta.url)),load=p=>JSON.parse(readFileSync(join(root,p),'utf8')),inflate=s=>inflateSync(Buffer.from(s,'base64'));
 const C=load('native-short-equivalences-and-1996.json').coordinate_catalogue,g=sampleNativeData(C,[[27,10]]),base=load('native-27-10-signed-24302-root-domain.json');
 const possible=inflate(base.positive_mask_zlib_base64),absolute=inflate(load('absolute-signed-635483-native-rechecked.json').bitmask_zlib_base64),horn=inflate(load('native-27-10-single-line-horn-16-axis-audit.json').new_conditional_signed_mask_zlib_base64);
 for(let i=0;i<possible.length;i++)possible[i]&=~(absolute[i]|horn[i]);
 const R=load('native-27-10-nonnative-incidence-span.json');if(createHash('sha256').update(possible).digest('hex')!==R.parent_positive_signed_sha256)throw Error('different signed mask');
 const fragments=[];for(const s of[0,1000,2000,3000]){const slab=inflate(load('native-27-10-physical-931/shard-'+s+'.json').zlib_base64);for(let i=0;i<slab.length/g.N;i++){const a=[];for(let x=0;x<g.N;x++)if(slab[i*g.N+x]===1)a.push(x);fragments.push(a);}}
 const allowed19=new Set(load('hosted-76/requests/first-72.json').signed_ids.filter(x=>x!==1553));
 console.log(JSON.stringify(replayNonnativeQuotient(g,R,load('complete-host-moment-minor.json').selected_host_bases,rebuildScopedNativeTables(g,C,base.kept_native),allowed19,possible,fragments)));
}
