/* Exhaustive extension of six-site templates for the sparse rank-two residual.
   Every six-subset either uses the full seven labels or is among the allowed
   templates; every seven-subset must use all seven. */
'use strict';
const unfold=w=>{const n=(1+Math.sqrt(1+8*w.length))/2,D=Array.from({length:n},()=>Array(n).fill(-1));let t=0;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)D[i][j]=D[j][i]=w[t++];return D;};
function cmb(n,r,base=0){if(!r)return [[]];const o=[];for(let i=base;i<=n-r;i++)for(const v of cmb(n,r-1,i+1))o.push([i,...v]);return o;}
function normalize(a){const map=Array(7).fill(-1);let k=0,v=0;for(const x of a){if(map[x]<0)map[x]=k++;v=v*7+map[x];}return [k,v];}
function permutations(v){if(v.length===0)return [[]];return v.flatMap(x=>permutations(v.filter(y=>y!==x)).map(a=>[x,...a]));}
function index(P){const h=new Set(),per=permutations([0,1,2,3,4,5]),e=cmb(6,2);
 for(const w of P){const D=unfold(w);for(const p of per)h.add(normalize(e.map(([a,b])=>D[p[a]][p[b]]))[1]);}return h;}
function hasKite(v){const [ab,ac,ad,bc,bd,cd]=v;if(new Set(v).size>3)return false;
 return ac===bc&&ad===bd||ab===bc&&ad===cd||ab===bd&&ac===cd||ab===ac&&bd===cd||ab===ad&&bc===cd||ac===ad&&bc===bd;}
function extensions(w,H,cb){
 const D=unfold(w),n=D.length,deg=D.map(row=>Array.from({length:7},(_,i)=>row.filter(x=>x===i).length)),Max=Math.max(...w),sp=[],N=Array(7).fill(0),J=Array(n).fill(-1);
 const sizes=[3,5,6],groups=sizes.map(k=>Array.from({length:n},(_,j)=>cmb(j,k-1).map(s=>[...s,j]).map(s=>({s,old:s.flatMap((a,i)=>s.slice(i+1).map(b=>D[a][b]))}))));
 function step(j,m){
  if(j===n){cb([...w,...J],D,J);return;}
  outer:for(let c=0;c<=Math.min(6,m+1);c++){
   if(deg[j][c]>=3||N[c]>=3)continue;J[j]=c;
   for(const {s:[a,b]} of groups[0][j])if(hasKite([D[a][b],D[a][j],J[a],D[b][j],J[b],c]))continue outer;
   for(const {s,old} of groups[1][j]){
    const v=[];let i=0;for(let a=0;a<5;a++){for(let b=a+1;b<5;b++)v.push(old[i++]);v.push(J[s[a]]);}
    const [k,key]=normalize(v);if(k<7&&!H.has(key))continue outer;
   }
   for(const {s,old} of groups[2][j])if(new Set([...old,...s.map(i=>J[i])]).size<7)continue outer;
   N[c]++;step(j+1,Math.max(m,c));N[c]--;
  }
 }step(0,Max);
}
function append(D,J){const w=[];for(let i=0;i<D.length;i++){for(let j=i+1;j<D.length;j++)w.push(D[i][j]);w.push(J[i]);}return w;}
module.exports={unfold,cmb,normalize,permutations,index,hasKite,extensions,append};
