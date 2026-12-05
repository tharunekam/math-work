function combinations(n,k,start=0,m=0,r=[]) {if(!k){r.push(m);return r;}for(let i=start;i<=n-k;i++)combinations(n,k-1,i+1,m|1<<i,r);return r;}
function sides(m) {const a=[];for(let x=m;x;x^=x&-x)a.push(m^(x&-x));return a;}
function closure(top) {const levels=[top];while(levels[0][0])levels.unshift([...new Set(levels[0].flatMap(sides))].sort((a,b)=>a-b));return levels;}
function smith(columnFaces,rowFaces) {
 const idx=new Map(rowFaces.map((r,i)=>[r,i]));
 const m=rowFaces.length,n=columnFaces.length;
 const a=Array.from({length:m},()=>Array(n).fill(0n));
 for(let j=0;j<n;j++)for(const [s,i] of sides(columnFaces[j]).map((x,i)=>[x,i]))a[idx.get(s)][j]=i%2?-1n:1n;
 const factors=[];
 for(let k=0;k<Math.min(m,n);k++) {
   let found=null;
   for(let i=k;i<m&&!found;i++)for(let j=k;j<n;j++)if(a[i][j]){found=[i,j];break;}
   if(!found)break;
   const swapRow=(u,v)=>{[a[u],a[v]]=[a[v],a[u]];};
   const swapCol=(u,v)=>{for(let i=0;i<m;i++)[a[i][u],a[i][v]]=[a[i][v],a[i][u]];};
   swapRow(k,found[0]);swapCol(k,found[1]);
   while(true) {
     let restart=false;
     for(let i=k+1;i<m;i++)if(a[i][k]) {
       const q=a[i][k]/a[k][k];
       for(let j=k;j<n;j++)a[i][j]-=q*a[k][j];
       if(a[i][k]){swapRow(k,i);restart=true;break;}
     }
     if(restart)continue;
     for(let j=k+1;j<n;j++)if(a[k][j]) {
       const q=a[k][j]/a[k][k];
       for(let i=k;i<m;i++)a[i][j]-=q*a[i][k];
       if(a[k][j]){swapCol(k,j);restart=true;break;}
     }
     if(restart)continue;
     for(let i=k+1;i<m&&!restart;i++)for(let j=k+1;j<n;j++)if(a[i][j]%a[k][k]){
       for(let h=k;h<n;h++)a[k][h]+=a[i][h];restart=true;break;
     }
     if(!restart)break;
   }
   const value=a[k][k]<0n?-a[k][k]:a[k][k];if(factors.length&&value%factors.at(-1))throw Error("divisibility failure");factors.push(value);
 }
 return {rank:factors.length,nonunit:factors.filter(x=>x>1n).map(String)};
}
function parityRank(edges, rows) {
 const parent=new Map(rows.map(r=>[r,r]));parent.set(0,0);
 function find(r){let a=r;while(parent.get(a)!==a)a=parent.get(a);while(r!==a){const b=parent.get(r);parent.set(r,a);r=b;}return a;}
 let rank=0;
 for(const e of edges)if(e.length){if(e.length>2)throw Error("not sparse");const a=find(e[0]),b=find(e[1]||0);if(a!==b){parent.set(a,b);rank++;}}
 return rank;
}
function examine(A,B) {
 const T=combinations(9,4),factors=[A.map(i=>T[i]),B.map(i=>T[i])].map(closure);
 const invariants=factors.map(L=>L.map((v,i)=>i?smith(v,L[i-1]):null));
 const tops=factors[0][4].flatMap(l=>factors[1][4].map(r=>l|(r<<9)));
 const old=new Set(tops.flatMap(sides)), all=combinations(18,8), ridges=combinations(18,7);
 const missing=ridges.filter(x=>!old.has(x));
 const topColumns=all.map(t=>sides(t).filter(r=>!old.has(r)));
 const sparse=topColumns.filter(c=>c.length<=2);
 const rank=19448-tops.length;
 const splits=[];
 for(let i=0;i<18;i++) {
   const b=1<<i;
   const preserved=missing.filter(r=>!!(r&b));
   const split=missing.length-preserved.length;
   const rest=topColumns.filter(c=>c.every(r=>r&b));
   const e=rest.filter(c=>c.length<=2);
   const obtained=parityRank(e,preserved);
   splits.push({apex:i,split,uncovered:rest.length-e.length,rank:obtained,expected:rank-split});
 }
 return {factors:factors.map(L=>L.map(l=>l.length)),invariants,vertices:18,dimension:7,topCount:tops.length,presentRidges:old.size,missingRidges:missing.length,candidateCount:all.length,bad:topColumns.length-sparse.length,sparseRank:parityRank(sparse,missing),rank,splits};
}

const first = [9,63,96,114,47,87,33,10,64,97,115,48,88,34,20,70,100,116,123,125,55,28,76,104,41,84,31,78,29,77,105,42,85,32,79];
const second = [3,58,92,37,12,5,60,94,39,14,7,61,22,71,26,10,64,25,74,29,16,66,96,112,47,18,68,98,114,49,30,75,101,40,81];
console.log(JSON.stringify(examine(first, second), null, 2));
