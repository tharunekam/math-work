"use strict";
const unit=1105920;
function fact(k){let p=1;for(let j=2;j<=k;j++)p*=j;return p;}
function squareProof(n,edges,ls){
 const m=Array.from({length:n},()=>Array.from({length:n},()=>[]));
 for(let a=0;a<edges.length;a++){const [i,j]=edges[a];m[i][j].push(ls[a]);if(i!==j)m[j][i].push(ls[a]);}
 const key=m.map(row=>row.map(l=>l.sort((a,b)=>a-b).join(',')));
 const pf=Array.from({length:n},(_,i)=>i);function fixedPositive(i,j){if(i===j)return true;const a=m[i][j];for(let k=0;k<a.length;k+=2)if(a[k]!==a[k+1])return false;return true;}
 function leaf(){let a=[],f=[];for(let i=0;i<n;i++){if(pf[i]===i)f.push(i);else if(i<pf[i])a.push(i);}if(!a.length)return false;
  for(let i=0;i<n;i++)for(let j=i;j<n;j++)if(key[i][j]!==key[pf[i]][pf[j]])return false;
  for(let i=0;i<f.length;i++)for(let j=i+1;j<f.length;j++)if(!fixedPositive(f[i],f[j]))return false;
  for(let mask=0;mask<(1<<(a.length-1));mask++){const L=a.map((v,i)=>mask>>i&1?pf[v]:v),R=L.map(v=>pf[v]);let ok=true;
    for(let i=0;i<L.length;i++)for(let j=0;j<R.length;j++){const ed=m[L[i]][R[j]];if(ed.length&&(i!==j||ed.some(l=>l%2)))ok=false;}if(ok)return true;}
  return false;}
 function invol(i){if(i===n)return leaf();if(pf[i]!==i)return invol(i+1);if(invol(i+1))return true;
  for(let j=i+1;j<n;j++)if(pf[j]===j){pf[i]=j;pf[j]=i;if(invol(i+1))return true;pf[i]=i;pf[j]=j;}return false;}return invol(0);
}
function catalogue(maximum){
 const signatures=Array.from({length:maximum+1},()=>new Map()),total=Array(maximum+1).fill(0),knownPositive=Array(maximum+1).fill(0);
 for(let n=1;n<=4;n++){
  const pairs=[];for(let i=0;i<n;i++)for(let j=i;j<n;j++)pairs.push([i,j]);
  function walk(at,budget,edges,mult){if(at<pairs.length){for(let e=0;e<=budget;e++){const [i,j]=pairs[at];walk(at+1,budget-e,edges.concat(Array.from({length:e},()=>[i,j])),mult*fact(e)*(i===j?2**e:1));}return;}if(budget)return;
   const deg=Array(n).fill(0),inc=deg.slice(),ng=deg.map(()=>[]);
   for(const [i,j]of edges){deg[i]++;deg[j]++;inc[i]++;if(i!==j){inc[j]++;ng[i].push(j);ng[j].push(i);}}
   if(deg.some(z=>z<3))return;
   const seen=new Set([0]);for(const v of seen)for(const a of ng[v])seen.add(a);if(seen.size<n)return;
   const weight=unit*deg.reduce((u,v)=>u*fact(v-1),1)/(fact(n)*mult);if(!Number.isSafeInteger(weight))throw Error("kernel weight");
   for(let mask=0;mask<2**n;mask++){const start=edges.map(([i,j])=>((mask>>i)^(mask>>j))&1?1:2),min=start.reduce((a,b)=>a+b,0);if(min>maximum)continue;
    function lengths(at,degree,list){if(at<edges.length){for(let l=start[at];degree+l-start[at]<=maximum;l+=2)lengths(at+1,degree+l-start[at],list.concat(l));return;}
     total[degree]+=weight;
     const multiplicities=new Map();for(let j=0;j<edges.length;j++){const [a,b]=edges[j];if(a!==b){const t=a+","+b+","+list[j];multiplicities.set(t,(multiplicities.get(t)||0)+1);}}
     if([...multiplicities.values()].every(v=>v%2===0)||squareProof(n,edges,list)){knownPositive[degree]+=weight;return;}
     // A pair of equal half-graphs can also be written as a sum of squares.
     const key=edges.map(([i,j],a)=>[i===j?1:0,list[a],Math.max(inc[i],inc[j])].join(":")).sort().join(",");
     signatures[degree].set(key,(signatures[degree].get(key)||0)+weight);
    }lengths(0,min,[]);
   }
  }walk(0,n+2,[],1);
 }
 return {unit,total,knownPositive,signatures:signatures.map(m=>[...m].map(([key,weight])=>({edges:key.split(",").map(z=>z.split(":").map(Number)),weight})))};
}
module.exports={catalogue};