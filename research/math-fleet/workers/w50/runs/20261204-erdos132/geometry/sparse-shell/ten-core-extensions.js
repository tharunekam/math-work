/* Rare-count residual with ten sites, seven hues, and every six sites exhibiting
   all seven hues. Test strong five-site templates before extending the labels. */
'use strict';
const {unfold,cmb,normalize,permutations,hasKite,append}=require('./short-pin-extensions.js');
const {grade}=require('./short-pin-dimension.js');
function index(words,n){const h=new Set(),per=permutations(Array.from({length:n},(_,i)=>i)),E=cmb(n,2);for(const w of words){const D=unfold(w);for(const v of per)h.add(normalize(E.map(([i,j])=>D[v[i]][v[j]]))[1]);}return h;}
function kind(w){const D=unfold(w);if(D.some(row=>row.some(c=>c>=0&&row.filter(x=>x===c).length>3)))return false;
 return !cmb(5,4).some(q=>{const v=cmb(4,2).map(([i,j])=>D[q[i]][q[j]]);return new Set(v).size<=2||hasKite(v);});}
function accept(w){if(!kind(w))return false;const k=1+Math.max(...w);if(k===6)return true;for(const d of [3,4,5,6]){
 const r=grade(w,d,1949,k===5?2:1);if(r.cols-r.rank<=(k===5?1:0))return false;
}return true;}
function ext(w,H,cb,previous=null){
 const D=unfold(w),n=D.length,deg=D.map(row=>Array.from({length:7},(_,i)=>row.filter(x=>x===i).length)),Max=Math.max(...w),N=Array(7).fill(0),J=Array(n).fill(-1);
 const groups=[3,4,5].map(k=>Array.from({length:n},(_,j)=>cmb(j,k-1).map(s=>[...s,j]).map(s=>({s,old:s.flatMap((a,i)=>s.slice(i+1).map(b=>D[a][b]))}))));
 function step(j,m){if(j===n){cb(append(D,J));return;}
  outer:for(let c=0;c<=Math.min(6,m+1);c++){
   if(deg[j][c]>=3||N[c]>=3)continue;J[j]=c;
   for(const {s:[a,b]} of groups[0][j]){const v=[D[a][b],D[a][j],J[a],D[b][j],J[b],c];if(new Set(v).size<=2||hasKite(v))continue outer;}
   for(const {s,old} of groups[1][j]){const v=[];let i=0;for(let a=0;a<4;a++){for(let b=a+1;b<4;b++)v.push(old[i++]);v.push(J[s[a]]);}
    const [k,key]=normalize(v);if(k<7&&!H.has(key))continue outer;}
   for(const {s,old} of groups[2][j]){
    const v=[];let it=0;for(let a=0;a<5;a++){for(let b=a+1;b<5;b++)v.push(old[it++]);v.push(J[s[a]]);}
    const [labels,key]=normalize(v);if(labels<7||(previous&&!previous.has(key)))continue outer;
   }
   N[c]++;step(j+1,Math.max(m,c));N[c]--;
  }
 }step(0,Max);
}
module.exports={index,kind,accept,ext};
