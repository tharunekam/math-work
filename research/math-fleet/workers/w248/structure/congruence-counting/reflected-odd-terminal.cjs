'use strict';
const {sparseShapes}=require('./verify-terminal-through-32.cjs');
function reflected(K,cap=2*K-1,opts={}){
 if(K%2!==1||K<1)throw Error('odd number of sites required');
 const k=(K+1)/2,g=sparseShapes(k),matrix=[],ids=new Map(),heights=[],inverses=[],rights=[];
 function put(a,b,c,d){if(a<0||!a&&(b<0||!b&&(c<0||!c&&d<0))){a=-a;b=-b;c=-c;d=-d;}
   const h=Math.max(...[a,b,c,d].map(Math.abs)),key=[a,b,c,d].join(',');if(h>=33554432)throw Error('integer precision');
   if(!ids.has(key)){ids.set(key,matrix.length);matrix.push([a,b,c,d]);heights.push(h);}return ids.get(key);}
 const I=put(1,0,0,1),S=put(0,-1,1,0),T=put(1,1,0,1),V=put(1,-1,0,1),letters=[S,T,V];
 function mul(i,j){const [a,b,c,d]=matrix[i],[e,f,g,h]=matrix[j];return put(a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h);}
 function iv(i){const [a,b,c,d]=matrix[i];return inverses[i]??(inverses[i]=put(d,-b,-c,a));}
 function ref(i){let[a,b,c,d]=matrix[i];return put(a,-b,-c,d);}
 function nbh(i){return rights[i]??(rights[i]=[i,...letters.map(t=>mul(i,t))]);}
 const tr=i=>Math.abs(matrix[i][0]+matrix[i][3]),gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
 let wave=[I],seen=new Set(wave),near=[I],far=[];
 for(let d=1;d<=3;d++){let next=[];for(const x of wave)for(const v of nbh(x))if(!seen.has(v)){seen.add(v);next.push(v);}
   wave=next;if(d<=2)near.push(...wave);else far=wave;}
 const cache=new Map();
 function* branch(state,k,c,sign,root=false){
   if(!k){yield [];return;}
   const [a,b,x,y]=g.states[state],key=[state,k,c,sign].join(',');
   if(!root&&k<=8&&cache.has(key)){yield* cache.get(key);return;}
   const t=sign===1?T:V,child0=mul(S,t),child1=mul(mul(child0,S),t),saved=[];
   for(const [q,l,i,z,r,j,w] of g.options(state,k,c)){
     const [C,,,F]=g.states[q.mask];if(root&&(x!==F||y!==C))continue;
     for(const A of branch(l,i,z,-sign))for(const B of branch(r,j,w,-sign)){
       let row=[];if(a)row.push(I);if(b)row.push(S);
       for(let h of A)row.push(mul(child0,h));for(let h of B)row.push(mul(child1,h));
       if(!root&&k<=8)saved.push(row);yield row;}}
   if(!root&&k<=8)cache.set(key,saved);
 }
 const rows={},shapes=[],stats={maxTrace:0,maxEntry:0,gcdChecks:0,withBoth:0};
 function possible(v,N,Nset,H){if(Nset.has(v))return true;if(heights[v]+H<1025)return false;
   for(let y of N)for(let sign of [-1,1]){stats.gcdChecks++;let c=0;for(let j=0;j<4;j++){c=gcd(c,matrix[v][j]-sign*matrix[y][j]);if(c&&c<1025)break;}
     if(c===0||c>=1025)return true;}return false;}
 function screen(A,N,budget){
   const Nset=new Set(N),H=Math.max(...N.map(i=>heights[i])),candidates=new Set();
   for(let x of A.slice(0,budget+1))for(let y of N)candidates.add(mul(y,iv(x)));
   let us=[],ts=[];for(let h of candidates){let t=tr(h);stats.maxTrace=Math.max(stats.maxTrace,t);
     const u=t===0||t>=1025,v=h!==I&&(t===2||t+2>=1025);if(!u&&!v)continue;
     let exterior=0;for(let x of A){let z=mul(h,x);stats.maxEntry=Math.max(stats.maxEntry,heights[z]);if(!possible(z,N,Nset,H)&&++exterior>budget)break;}
     if(exterior<=budget){if(u)us.push(h);if(v)ts.push(h);}
   }
   if(us.length&&ts.length)stats.withBoth++;
   return [Number(!!us.length),Number(!!ts.length),Number(!!(us.length&&ts.length))];
 }
 for(const state of [8,9,10,11])for(let c=1;2*c-2<=cap;c++){
   for(const h of branch(state,k,c,1,true)){
     const A=[...new Set([...h,...h.map(ref)])],N=[...new Set(A.flatMap(nbh))],size=N.length;
     if(A.length!==K||size!==2*c-2||!A.includes(I)||A.includes(S))throw Error('half geometry '+[K,state,c,A.length,size]);
     const row=rows[size]??=(new Array(5).fill(0));row[0]++;
     const A2=new Set(A.flatMap(x=>near.map(y=>mul(x,y))));
     if(!A.every(x=>far.some(y=>!A2.has(mul(x,y)))))continue;row[1]++;
     if(opts.shapes){shapes.push({size,A:A.map(i=>matrix[i])});continue;}
     if(size>=2*K)continue;
     const [u,t,b]=screen(A,N,2*K-1-size);row[2]+=u;row[3]+=t;row[4]+=b;
   }
 }
 return {K,cap,rows,stats,...(opts.shapes?{shapes}:{})};
}
if(require.main===module)console.log(JSON.stringify(reflected(Number(process.argv[2]))));
module.exports={reflected};
