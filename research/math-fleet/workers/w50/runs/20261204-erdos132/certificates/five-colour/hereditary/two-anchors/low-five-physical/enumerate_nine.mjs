import fs from 'node:fs';
import { createHash } from 'node:crypto';
function makePositiveStars(L5,L6){
 const perms=a=>a.length?a.flatMap((x,i)=>perms(a.filter((_,j)=>j!==i)).map(t=>[x,...t])):[[]];
 const S5=perms([0,1,2,3,4]),lex=(n,i,j)=>{const a=Math.min(i,j),b=Math.max(i,j);return a*(2*n-a-1)/2+b-a-1;};
 const relabel=colours=>{const d=new Map();let code=0;for(const c of colours){if(!d.has(c))d.set(c,d.size);code=6*code+d.get(c);}return code;};
 const lookup=new Map();L5.forEach((w,id)=>{if(Math.max(...w)>3)return;const key=relabel(w);if(lookup.has(key))throw Error('duplicated raw indexed five word');lookup.set(key,id);});
 const sets=new Map([...lookup.values()].map(id=>[id,new Set()]));
 for(const [id,w]of L6){for(let e=0;e<6;e++){const verts=[0,1,2,3,4,5].filter(v=>v!==e);for(const order of S5){const pi=order.map(i=>verts[i]),observed=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)observed.push(w[lex(6,pi[i],pi[j])]);const a=lookup.get(relabel(observed));if(a===undefined)continue;
 const map=[-1,-1,-1,-1,-1],used=new Set;for(let i=0;i<10;i++){map[observed[i]]=L5[a][i];used.add(L5[a][i]);}
 const unknown=[0,1,2,3,4].filter(c=>map[c]<0),free=[0,1,2,3,4].filter(c=>!used.has(c));
 for(const perm of perms(free)){unknown.forEach((c,i)=>map[c]=perm[i]);sets.get(a).add(pi.reduce((code,i)=>5*code+map[w[lex(6,i,e)]],0));}
 }}}
 return [...sets].filter(([id,v])=>v.size>0).sort((a,b)=>a[0]-b[0]).map(([id,v])=>[id,[...v].sort((a,b)=>a-b)]);
}
function lowFiveSearch(L5,models,negative,stars,ids,maxOutside=4){
const seq=n=>Array.from({length:n},(_,i)=>i);
function perms(arr){return arr.length?arr.flatMap((x,i)=>perms(arr.filter((_,j)=>j!==i)).map(t=>[x,...t])):[[]];}
function sets(n,r){let a=[];function take(s,off){if(s.length===r){a.push(s.slice());return;}for(let i=off;i<n;i++){s.push(i);take(s,i+1);s.pop();}}take([],0);return a;}
function slots(n){const E=seq(n).map(()=>Array(n).fill(-1));let z=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)E[i][j]=E[j][i]=z++;return E;}
function indexWords(n,entries){const es=slots(n),Maps=perms(seq(n)).map(pi=>{const l=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)l.push(es[pi[i]][pi[j]]);return l;});
const dst=new Set;for(const w of entries){const names=new Int8Array(5);for(const order of Maps){let next=0,k=0;names.fill(-1);for(const t of order){const c=w[t];if(names[c]===-1)names[c]=next++;k=6*k+names[c];}dst.add(k);}}return dst;}
const five=indexWords(5,L5.filter(w=>Math.max(...w)<5)),six=indexWords(6,models[6].map(x=>x[1])),signed=indexWords(7,Object.values(negative));const fiveSix=sets(6,5);const N=9,mat=seq(N).map(()=>new Int8Array(N).fill(-1));const names=new Int8Array(5);
function normalized(s){let code=0,next=0;names.fill(-1);for(let i=0;i<s.length;i++)for(let j=i+1;j<s.length;j++){const h=mat[s[i]][s[j]];if(names[h]===-1)names[h]=next++;code=6*code+names[h];}return [code,next];}
const memory=new Map;function allowed6(site){const [z]=normalized(site);if(six.has(z))return true;if(memory.has(z))return memory.get(z);let ok=true;for(const cut of fiveSix){const [w,h]=normalized(cut.map(j=>site[j]));if(h<5||!five.has(w)){ok=false;break;}}memory.set(z,ok);return ok;}
const SIX={},SEVEN={};for(let m=2;m<=4;m++){const tail=seq(m).map(j=>5+j);SIX[m]=sets(5,6-m).map(a=>a.concat(tail));SEVEN[m]=sets(5,7-m).map(a=>a.concat(tail));}
const slot=(i,j)=>j*(j-1)/2+i,key=(s,e)=>s.join(',')+'|'+e.join('');
function register(c,cut){const old=c.s.map((_,j)=>j).filter(j=>j!==cut),e=[];for(let j=1;j<old.length;j++)for(let i=0;i<j;i++)e.push(c.e[slot(old[i],old[j])]);return key(old.map(j=>c.s[j]),e);}
const reports=[],terminalMaps=[],targetIdx=new Map();
function canonical(n,w,witness=false){const m=slots(n),V=seq(n),H=seq(5),d=V.map(()=>[0,0,0,0,0]);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){d[i][w[m[i][j]]]++;d[j][w[m[i][j]]]++;}
const cmp=(a,b)=>a-b;const signatures=H.map(h=>d.map(r=>r[h]).sort(cmp).join(','));const vs=V.map(i=>H.map(h=>signatures[h]+':'+d[i][h]).sort().join(';')),sorted=vs.slice().sort();let best=null,bestOrder,bestHues;const pi=[];function go(mask){if(pi.length===n){const names=[-1,-1,-1,-1,-1];let next=0,k='';for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const v=w[m[pi[i]][pi[j]]];if(names[v]===-1)names[v]=next++;k+=names[v];}if(best===null||k<best){best=k;if(witness){bestOrder=pi.slice();for(let h=0;h<5;h++)if(names[h]<0)names[h]=next++;bestHues=names;}}return;}for(const i of V)if(!(mask&(1<<i))&&vs[i]===sorted[pi.length]){pi.push(i);go(mask|1<<i);pi.pop();}}go(0);return witness?{key:best,order:bestOrder,hues:bestHues}:best;}
for(let n=7;n<=5+maxOutside;n++){targetIdx.set(n,new Map(models[n].map(([id,w])=>[canonical(n,w),id])));}
const namedNine=new Map(models[9].map(([id,w])=>[id,{raw:w,...canonical(9,w,true)}]));
for(const[id,allow]of stars.filter(([id])=>!ids||ids.includes(id))){const w=L5[id],digit=new Map(allow.map(q=>[q,seq(5).map(j=>Math.floor(q/5**(4-j))%5)]));let z=0;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)mat[i][j]=mat[j][i]=w[z++];let bank=new Map(allow.map(q=>[key([q],[]),{s:[q],e:[]}]));
const levels={};for(let m=2;m<=maxOutside;m++){
const groups=new Map(),fresh=new Map();for(const a of bank.values()){const id=register(a,m-2);if(!groups.has(id))groups.set(id,[]);groups.get(id).push(a);}
let trials=0,faces=0,oldSix=0,unresolved=0;const targets=new Set(),otherExamples=[];
for(const items of groups.values())for(const a of items)for(const b of items){if(a.s[m-2]>b.s[m-2])continue;for(let hc=0;hc<5;hc++){
trials++;const c={s:[...a.s,b.s[m-2]],e:[...a.e,...b.e.slice(slot(0,m-2)),hc]},ck=key(c.s,c.e);if(fresh.has(ck))continue;if(m>2&&!c.s.every((_,i)=>bank.has(register(c,i))))continue;faces++;
for(let j=0;j<m;j++){const old=digit.get(c.s[j]);for(let i=0;i<5;i++)mat[i][5+j]=mat[5+j][i]=old[i];for(let i=0;i<j;i++)mat[5+i][5+j]=mat[5+j][5+i]=c.e[slot(i,j)];}
if(!SIX[m].every(allowed6))continue;oldSix++;
if(SEVEN[m].some(t=>signed.has(normalized(t)[0])))continue;fresh.set(ck,c);
const raw=[];for(let i=0;i<5+m;i++)for(let j=i+1;j<5+m;j++)raw.push(mat[i][j]);const view=canonical(5+m,raw,m===4),canonicalWord=m===4?view.key:view,target=targetIdx.get(5+m).get(canonicalWord);
if(m===4){const row=target===undefined?{raw:[...canonicalWord].map(Number),order:seq(9),hues:seq(5)}:namedNine.get(target),site=Array(9),palette=row.hues.map(z=>view.hues.indexOf(z));for(let i=0;i<9;i++)site[row.order[i]]=view.order[i];for(let i=0;i<9;i++)for(let j=i+1;j<9;j++){const a=site[i],b=site[j];if(palette[row.raw[i*(17-i)/2+j-i-1]]!==mat[a][b])throw Error("bad nine-site witness");}terminalMaps.push([id,c.s,c.e.join(''),target??canonicalWord,site.join(''),palette.join('')]);}if(target!==undefined)targets.add(target);else{unresolved++;if((m===4 || otherExamples.length<3) && !otherExamples.includes(canonicalWord))otherExamples.push(canonicalWord);}
}}levels[m]={trials,faces,oldSix,relativeCandidates:fresh.size,named:targets.size,sortedIds:[...targets].sort((a,b)=>a-b),unresolved,otherExamples};bank=fresh;
}reports.push([id,levels]);}return {reports,terminalMaps,labels:{five:five.size,six:six.size,signedSeven:signed.size},cache:memory.size};}
const [fiveFile,levelsFile,output]=process.argv.slice(2);
if(!fiveFile||!levelsFile||!output)throw Error("Usage: node enumerate_nine.mjs L5.json inputs.json output-directory");
function input(path,expected) { const raw=fs.readFileSync(path); if(createHash("sha256").update(raw).digest("hex")!==expected)throw Error("Input SHA256 differs: "+path); return JSON.parse(raw); }
const L5=input(fiveFile,"05b8d5e7967c2a694f893eee6e7624f53e55671b5deb1e0abd679cca60811ab7").patterns;
const models=input(levelsFile,"9d1befed2dd6c8eb527866ff2883861416d30991597feaab7887b9bcaaaf8087").models;
const stars=makePositiveStars(L5,models[6]);
const r=lowFiveSearch(L5,models,{},stars,null,4);
fs.mkdirSync(output,{recursive:true});
fs.writeFileSync(output+"/terminal-maps.json",JSON.stringify(r.terminalMaps)+"\n");
delete r.terminalMaps;
fs.writeFileSync(output+"/anchored-census.json",JSON.stringify(r)+"\n");
if(stars.length!==254 || r.reports.length!==254)throw Error("missing source charts");
