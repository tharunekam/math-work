// Exact certificate for a noncopy maximum-order Paley17 replacement.
function* combinations(xs,k,i=0,a=[]){if(k===0){yield a;return}for(let j=i;j<=xs.length-k;j++)yield* combinations(xs,k-1,j+1,[...a,xs[j]])}
const V=Array.from({length:17},(_,i)=>i),res=new Set(V.slice(1).map(i=>i*i%17));
const adj=(a,b)=>+res.has((a-b+17)%17);
const E=[0,1,2,3,6,7,8,10,12,13,16], U=[4,5,9,11,14,15], T=[0,1,3,7,10,6];
const W=V.filter(w=>!T.includes(w)), h=E.length, e=13, row=E.indexOf(e);
function assert(x,msg){if(!x)throw Error(msg)}
assert(E.length+U.length===17&&new Set([...E,...U]).size===17,'partition');
assert(T.length===U.length&&new Set(T).size===T.length,'embedding injective');
assert([...combinations(U.map((_,i)=>i),2)].every(([i,j])=>adj(U[i],U[j])===adj(T[i],T[j])),'embedding preserves colors');
let fourSets=0;for(const K of combinations(V,4)){fourSets++;const colors=new Set([...combinations(K,2)].map(([a,b])=>adj(a,b)));assert(colors.size===2,'Paley graph avoidance')}
const old=E.map(x=>U.map(u=>adj(x,u)).join('')), neu=W.map(x=>T.map(u=>adj(x,u)).join(''));
const dist=(p,q)=>[...p].filter((c,i)=>c!==q[i]).length;
const exact=[],near=[];for(let i=0;i<h;i++)for(let j=0;j<h;j++){const d=dist(old[i],neu[j]);if(d===0)exact.push([i,j]);if(d<=1)near.push([i,j])}
const Z=E.map((_,i)=>i).filter(i=>i!==row);
assert(exact.every(([i,j])=>Z.includes(i)),'exact-copy relation covered');
assert(U.every(u=>adj(e,u)===1),'deficient color blue');
const F=[[],[]];
for(let r=1;r<=3;r++)for(const B of combinations(W.map((_,i)=>i),r))for(const c of [0,1]){
 if(![...combinations(B,2)].every(([i,j])=>adj(W[i],W[j])===c))continue;
 if([...combinations(U.map((_,i)=>i),3-r)].some(S=>[...combinations(S,2)].every(([i,j])=>adj(U[i],U[j])===c)&&S.every(i=>adj(e,U[i])===c&&B.every(j=>adj(W[j],T[i])===c))))F[c].push(B)
}
const sat=(mask,short)=>F.every((fam,c)=>fam.every(B=>(short&&B.length>2)||B.some(i=>((mask>>i)&1)!==c)));
let shortPaints=0,fullPaints=0;for(let m=0;m<2**h;m++){shortPaints+=+sat(m,true);fullPaints+=+sat(m,false)}
assert(sat(0,true)&&!sat(0,false),'all-blue paint separates');
assert(shortPaints>0&&fullPaints===0,'strict short/full gap');
assert(neu.every(p=>dist(old[row],p)>0),'genuinely noncopy old row');
const matching=(L)=>{const m=new Map();function dfs(i,S){for(const [a,j] of L)if(a===i&&!S.has(j)){S.add(j);if(!m.has(j)||dfs(m.get(j),S)){m.set(j,i);return true}}return false}return E.reduce((v,_,i)=>v+Number(dfs(i,new Set())),0)};
const result={E,U,T,W,oldRows:old,newRows:neu,oldRow:e,coverOldVertices:Z.map(i=>E[i]),coverCost:Z.length,fourSets,exactMatching:matching(exact),radiusOneMatching:matching(near),exactPairs:exact,shortClauses:F.map(f=>f.filter(B=>B.length<=2).length),longClauses:F.map(f=>f.filter(B=>B.length>2).length),shortPaints,fullPaints,blueTriangle:F[0].find(B=>B.length===3).map(i=>W[i]),paintsChecked:2**h};
console.log(JSON.stringify(result,null,2));
