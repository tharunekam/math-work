import fs from 'node:fs';
import { fileURLToPath } from 'node:url';
const records=fs.readFileSync(fileURLToPath(new URL('../models.tsv',import.meta.url)), 'utf8').trim().split(/\r?\n/);
const models={};
for(const line of records){const [id,status,n,w]=line.split(/\s+/);if(status==='K')(models[n]??=[]).push(w);}

function hereditaryLayers(models, maxSize=9) {
const seq=n=>Array.from({length:n},(_,i)=>i);
function perms(a,f,p=0){if(p===a.length){f(a);return;}for(let i=p;i<a.length;i++){[a[i],a[p]]=[a[p],a[i]];perms(a,f,p+1);[a[i],a[p]]=[a[p],a[i]];}}
function mat(w){let n=(1+Math.sqrt(1+8*w.length))/2,M=seq(n).map(()=>new Uint8Array(n)),i=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)M[a][b]=M[b][a]=+w[i++];return M;}
let names=new Int8Array(4);function code(M,vs){names.fill(-1);let t=0,k=0,hi=0,used=0;for(let a=0;a<vs.length;a++)for(let b=a+1;b<vs.length;b++){let c=M[vs[a]][vs[b]];if(names[c]<0)names[c]=used++;k=4*k+names[c];if(++t===14){hi=k;k=0;}}return t<=26?hi*4**(t-14)+k:hi+':'+k;}
function group(M,idx,set){perms(idx,p=>set.add(code(M,p)));}
const layers={6:models[6]},report=[],allowed=new Set;
for(let w of models[6])group(mat(w),seq(6),allowed);
for(let n=7;n<=maxSize;n++){
const input=layers[n-1],next=[],known=new Set,novel=new Set,words=models[n]??[];
if(n<=8)for(let w of words)group(mat(w),seq(n),known);
const cuts=[];for(let mask=0;mask<(1<<n);mask++){let v=seq(n).filter(i=>(mask>>i)&1);if(v.length===6&&v.at(-1)===n-1)cuts.push(v);}
let raw=0,off=0;
for(const w of input){let S=mat(w),M=seq(n).map(()=>new Uint8Array(n));for(let a=0;a<n-1;a++)for(let b=0;b<n-1;b++)M[a][b]=S[a][b];
function fill(i){if(i===n-1){raw++;let word=seq(n).flatMap(a=>seq(n).slice(a+1).map(b=>M[a][b])).join(''),c=code(M,seq(n));if(known.has(c))return;off++;if(!novel.has(c)){next.push(word);group(M,seq(n),novel);}return;}
for(let col=0;col<4;col++){M[i][n-1]=M[n-1][i]=col;let pass=true;for(let cut of cuts)if(cut.at(-2)===i&&!allowed.has(code(M,cut))){pass=false;break;}if(pass)fill(i+1);}}
fill(0);}
layers[n]=[...words,...next];report.push({n,roots:input.length,raw,extraOriented:off,extra:next.length,extraWords:next});}
return report;
}
console.log(JSON.stringify(hereditaryLayers(models,8)));
