// Exact ternary projective-plane regression; W102 conditional q84 support.
function verify(){
 const P=[];for(let a=0;a<3;a++)for(let b=0;b<3;b++)for(let c=0;c<3;c++){let v=[a,b,c];if(v.find(Boolean)===1)P.push(v)}
 const dot=(v,w)=>v.reduce((s,x,i)=>s+x*w[i],0)%3;
 const lines=P.map(v=>P.flatMap((w,i)=>dot(v,w)===0?[i]:[]));
 const q=S=>Array.from({length:9},(_,k)=>S.reduce((s,x)=>s+P[x][Math.floor(k/3)]*P[x][k%3],0)%3).join("");
 function* subsets(n,k,start=0,prefix=[]){if(!k){yield prefix;return}for(let i=start;i<=n-k;i++)yield* subsets(n,k-1,i+1,[...prefix,i])}
 const missing=S=>{let l=lines.find(l=>S.every(x=>l.includes(x)));return l?l.find(x=>!S.includes(x)):-1};
 const triples=[...subsets(13,3)],groups=new Map();
 for(let S of triples){let k=q(S);if(!groups.has(k))groups.set(k,[]);groups.get(k).push(S)}
 let disjointEqual=0;
 for(let g of groups.values())for(let i=0;i<g.length;i++)for(let j=i+1;j<g.length;j++){
  const A=g[i],B=g[j];if(A.some(x=>B.includes(x)))continue;
  disjointEqual++;if(missing(A)<0||missing(A)!==missing(B))throw Error("equal triple moment");
 }
 const p=P.findIndex(v=>v.join("")==="100"),target=q([p]),good=[];
 for(let S of subsets(13,6))if(q(S)===target){
  if(S.includes(p))throw Error("centre included");
  let through=lines.filter(l=>l.includes(p)&&l.filter(x=>x!==p).every(x=>S.includes(x)));
  if(through.length!==2)throw Error("not two punctured lines");
  good.push(S);
 }
 if(triples.length!==286||good.length!==6||disjointEqual!==78)throw Error("unexpected counts "+JSON.stringify({disjointEqual,good:good.length}));
 return {points:P.length,lines:lines.length,triples:triples.length,disjointEqual,sixSets:1716,validSixSets:good.length};
}
console.log(JSON.stringify(verify()));
