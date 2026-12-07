'use strict';
const {sparseShapes}=require('./verify-terminal-through-32.cjs');

function rooted(K,goal,rootState,options={}){
 const grammar=sparseShapes(K,goal-2*K+1),matrix=[],ids=new Map();
 function intern(a,b,c,d){
   if(a<0||a===0&&(b<0||b===0&&(c<0||c===0&&d<0))){a=-a;b=-b;c=-c;d=-d;}
   if(Math.max(Math.abs(a),Math.abs(b),Math.abs(c),Math.abs(d))>=33554432)throw Error('integer bound');
   const key=a+','+b+','+c+','+d;
   let i=ids.get(key);if(i!==undefined)return i;i=matrix.length;ids.set(key,i);matrix.push([a,b,c,d]);return i;
 }
 function mul(i,j){const [a,b,c,d]=matrix[i],[e,f,g,h]=matrix[j];
   return intern(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h);
 }
 function inv(i){const[a,b,c,d]=matrix[i];return intern(d,-b,-c,a);}
 const I=intern(1,0,0,1),S=intern(0,-1,1,0),T=intern(1,1,0,1),V=inv(T),marks=[S,T,V];
 const far=[],two=[];let wave=[I],seen=new Set(wave);
 for(let k=0;k<=3;k++){
   (k===3?far:two).push(...wave);
   if(k===3)break;
   const nx=[];for(const x of wave)for(const s of marks){const id=mul(x,s);if(!seen.has(id)){seen.add(id);nx.push(id);}}
   wave=nx;
 }
 const local=[],nearby=[],distant=[],lm=new Map();
 function moved(h,i){let tab=lm.get(h);if(!tab){tab=[];lm.set(h,tab);}return tab[i]??(tab[i]=mul(h,i));}
 function neighbors(i){return local[i]??(local[i]=[i,...marks.map(h=>mul(i,h))]);}
 function shell(i,r){return r===2?(nearby[i]??(nearby[i]=two.map(w=>mul(i,w)))):
    (distant[i]??(distant[i]=far.map(w=>mul(i,w))));}
 const tags=[],shadow=[];let stamp=0,tag=0;
 function exposed(A){
   ++stamp;
   for(const i of A)for(const w of shell(i,2))shadow[w]=stamp;
   for(const i of A)if(!shell(i,3).some(w=>shadow[w]!==stamp))return false;
   return true;
 }
 const optionsMemo=new Map(),small=new Map();let rootGenerated=0,rootExposed=0,withS=0,withST=0,unresolved=[];
 const stats={largeTests:0,gcdTests:0,maxTrace:0,maxProduct:0,maxRelative:0};
 function opts(s,k,c){const index=s+16*(k+32*c);if(!optionsMemo.has(index))optionsMemo.set(index,grammar.options(s,k,c));return optionsMemo.get(index);}
 const transforms={};for(const sign of [1,-1]){let b=mul(S,sign===1?T:V);transforms[sign]=[b,mul(b,b)];}
 function* cases(s,k,c,sign,top=false){
   if(!k){yield [];return;}
   const cacheIndex=(s+16*(k+32*c))*2+Number(sign>0);
   if(k<=8&&small.has(cacheIndex)){yield*small.get(cacheIndex);return;}
   const saved=[], [a,b]=grammar.states[s], [h,j]=transforms[sign],cs=opts(s,k,c);
   for(let oi=0;oi<cs.length;oi++){
     if(top&&options.indices&&!options.indices.includes(oi))continue;
     const [,l,i,z,r,n,w]=cs[oi];
     for(const L of cases(l,i,z,-sign)){
       const prefix=[];if(a)prefix.push(I);if(b)prefix.push(S);
       for(const id of L)prefix.push(moved(h,id));
       for(const R of cases(r,n,w,-sign)){
         const row=prefix.slice();for(const id of R)row.push(moved(j,id));
         if(top)rootGenerated++;
         if(k>=6&&!exposed(row))continue;
         if(k<=8)saved.push(row);
         yield row;
       }
     }
   }
   if(k<=8)small.set(cacheIndex,saved);
 }
 const bound=i=>Math.max(...matrix[i].map(Math.abs)),absTrace=i=>Math.abs(matrix[i][0]+matrix[i][3]);
 function gcd(a,b){while(b){const z=a%b;a=b;b=z;}return Math.abs(a);}
 function possibleMatch(v,N,H){
   if(tags[v]===tag)return true;
   const h=bound(v);stats.maxProduct=Math.max(stats.maxProduct,h);
   if(h+H<1025)return false;
   stats.largeTests++;
   for(const b of N)for(const sign of [-1,1]){
     let g=0;for(let i=0;i<4;i++){g=gcd(g,Math.abs(matrix[v][i]-sign*matrix[b][i]));if(g&&g<1025)break;}
     stats.gcdTests++;
     if(!g||g>=1025)return true;
   }
   return false;
 }
 function test(A){
   tag++;const N=[];let H=0;
   for(const i of A)for(const v of neighbors(i))if(tags[v]!==tag){tags[v]=tag;N.push(v);H=Math.max(H,bound(v));}
   if(N.length!==goal||A.length!==K)throw Error('wrong rooted geometry');
   const anchorInv=inv(A[0]);let us=[],vs=[];
   for(const v of N){
     const h=mul(v,anchorInv),tr=absTrace(h);stats.maxTrace=Math.max(tr,stats.maxTrace);
     const u=tr===0||tr>=1025,w=h!==I&&(tr===2||tr+2>=1025);
     if(!u&&!w)continue;
     // A single missing target already excludes the left mark: goal=2*K−1.
     let survives=true;for(let q=A.length-1;q>=0;q--)if(!possibleMatch(mul(h,A[q]),N,H)){survives=false;break;}
     if(survives){if(u)us.push(h);if(w)vs.push(h);}
   }
   if(us.length)withS++;if(us.length&&vs.length)withST++;
   for(const h of us)for(const t of vs){const v=absTrace(mul(h,t));stats.maxRelative=Math.max(stats.maxRelative,v);
    if(v===1||v+1>=1025){if(unresolved.length<5)unresolved.push({A:A.map(i=>matrix[i]),h:matrix[h],t:matrix[t]});}
   }
 }
 if(goal!==2*K-1)throw Error('the single-escape test requires exactly one missing site');
 let expected=0,roots=grammar.roots(K).filter(([s,k,c])=>s===rootState&&c+grammar.states[s][0]+grammar.states[s][1]===goal);
 for(const [s,k,c] of roots){
   expected+=opts(s,k,c).reduce((n,z,i)=>n+(!options.indices||options.indices.includes(i)?grammar.count(z[1],z[2],z[3])*grammar.count(z[4],z[5],z[6]):0),0);
   for(const A of cases(s,k,c,1,true)){rootExposed++;test(A);}
 }
 return {K,goal,rootState,expected,rootGenerated,rootExposed,withS,withST,unresolved,stats,matrixIds:matrix.length};
}
function pieces(K=22,goal=43){
 const g=sparseShapes(K,goal-2*K+1),out=[];
 for(const [s,k,c] of g.roots(K)){
  if(c+g.states[s][0]+g.states[s][1]!==goal)continue;
  const choices=g.options(s,k,c).map((z,i)=>({i,n:g.count(z[1],z[2],z[3])*g.count(z[4],z[5],z[6])})).sort((a,b)=>b.n-a.n||a.i-b.i);
  const bins=Array.from({length:8},()=>({state:s,n:0,indices:[]}));
  for(const q of choices){const j=bins.reduce((j,b,i)=>b.n<bins[j].n?i:j,0);bins[j].n+=q.n;bins[j].indices.push(q.i);}
  out.push(...bins);
 }
 return out;
}
if(require.main===module){
 const k=22,goal=43,index=Number(process.argv[2]),groups=pieces(k,goal);
 if(!Number.isInteger(index)||index<0||index>=groups.length)throw Error('shard index');
 const group=groups[index],r=rooted(k,goal,group.state,{indices:group.indices});
 if(r.expected!==group.n||r.unresolved.length)throw Error('possible unresolved congruence or missed inputs');
 console.log(JSON.stringify({index,...r}));
}
module.exports={rooted,pieces};

