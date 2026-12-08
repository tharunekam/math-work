'use strict';
function pairs(n){const z=[];for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)z.push([i,j]);return z;}
function permutations(n){const a=[];function go(s,p){if(!p.length)a.push(s);else for(const i of p)go([...s,i],p.filter(x=>x!==i));}go([],Array.from({length:n},(_,i)=>i));return a;}
function subsets(n,k){const a=[];function go(s,b){if(s.length===k){a.push(s);return;}for(let i=b;i<=n-k+s.length;i++)go([...s,i],i+1);}go([],0);return a;}
function normal(a){const v=[],w=[];for(const x of a){if(!v.includes(x))v.push(x);w.push(v.indexOf(x));}return w.join('');}
function matrix(n,w){const a=Array.from({length:n},()=>Array(n).fill(-1));for(const [k,[i,j]]of pairs(n).entries())a[i][j]=a[j][i]=+w[k];return a;}
function board(w,s,e){const a=matrix(12,'0'.repeat(66)),p=matrix(7,w);for(const [i,j]of pairs(7))a[i][j]=a[j][i]=p[i][j];for(let i=0;i<5;i++){for(let j=0;j<7;j++)a[j][7+i]=a[7+i][j]=+s[i][j];for(let j=0;j<i;j++)a[7+j][7+i]=a[7+i][7+j]=e[i][j];}return a;}
function labelMap(a,b){
 const n=a.length,nc=Math.max(...a.flat())+1;if(n!==b.length||nc!==Math.max(...b.flat())+1)return false;
 const hist=(M)=>{const f=Array(nc).fill(0);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)f[M[i][j]]++;return f;},A=hist(a),B=hist(b),cm=Array(nc).fill(-1);
 function nodes(){const sig=(v,grid,c)=>{const d=Array(nc).fill(0);for(let j=0;j<n;j++)if(j!==v)d[c?cm[grid[v][j]]:grid[v][j]]++;return d.join();};
 const right=Array.from({length:n},(_,i)=>sig(i,b,false)),opt=Array.from({length:n},(_,i)=>{const t=sig(i,a,true);return right.flatMap((q,j)=>q===t?[j]:[]);});
 const ids=Array.from({length:n},(_,i)=>i).sort((i,j)=>opt[i].length-opt[j].length),v=Array(n).fill(-1),used=new Set();
 function recur(k){if(k===n)return {vertices:v.slice(),hues:cm.slice()};const i=ids[k];for(const j of opt[i]){if(used.has(j))continue;let ok=true;for(let z=0;z<k;z++){const h=ids[z];if(cm[a[i][h]]!==b[j][v[h]]){ok=false;break;}}if(!ok)continue;v[i]=j;used.add(j);const t=recur(k+1);if(t)return t;used.delete(j);v[i]=-1;}return false;}return recur(0);}
 const rem=new Set();function colors(i){if(i===nc)return nodes();for(let j=0;j<nc;j++){if(rem.has(j)||A[i]!==B[j])continue;cm[i]=j;rem.add(j);const out=colors(i+1);if(out)return out;rem.delete(j);}return false;}return colors(0);
}

const boundaryWord='000011001220012012001100221010230012130310231432130231030335343002';
function classifiers(reference){const reps=reference.rows.filter(r=>r.order===12).map(r=>[String(r.index),matrix(12,r.word)]);reps.push(['boundary',matrix(12,boundaryWord)]);return function(w,stars,mutual){const A=board(w,stars,mutual),raw=normal(pairs(12).map(([i,j])=>A[i][j])),M=matrix(12,raw);for(const [id,g]of reps)if(labelMap(M,g))return id;throw Error('uncatalogued twelve-site word: '+raw);};}
function checkBoundary(gramAlgebra){const pts=[0,1,2,3,5,6,7,11],m=matrix(12,boundaryWord),word=normal(pairs(8).map(([i,j])=>m[pts[i]][pts[j]])),algebra=gramAlgebra(word,8);algebra.close(3);const p=algebra.eliminants();if(p.some(f=>!f||f.length!==2)||!p.some((f,i)=>p.slice(0,i).some(q=>BigInt(f[0])*BigInt(q[1])===BigInt(q[0])*BigInt(f[1]))))throw Error('boundary word has no repeated required hue');return {word,points:pts,eliminants:p};}
module.exports={classifiers,checkBoundary};
