// Independent replay: enumerate affine caps, physical three-slot assignments, and group triple multisets.
function replay(){
 const points=Array.from({length:9},(_,i)=>[Math.floor(i/3),i%3]), add=(x,y)=>3*((points[x][0]+points[y][0])%3)+(points[x][1]+points[y][1])%3, neg=x=>add(x,x), dif=(x,y)=>add(x,neg(y)), par=(x,y)=>x===y||x===neg(y), square=[0,1,3,4];
 let caps=0;const images=new Set();
 for(let a=1;a<9;a++)for(let b=1;b<9;b++)if(!par(a,b))for(let z=0;z<9;z++)images.add([z,add(z,a),add(z,b),add(z,add(a,b))].sort((a,b)=>a-b).join(","));
 for(let a=0;a<9;a++)for(let b=a+1;b<9;b++)for(let c=b+1;c<9;c++)for(let d=c+1;d<9;d++){let X=[a,b,c,d],good=true;for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let k=j+1;k<4;k++)if(add(add(X[i],X[j]),X[k])===0)good=false;if(good){caps++;if(!images.has(X.join(",")))throw Error("cap not square")}}
 if(caps!==54||images.size!==54)throw Error("square orbit");
 const triples=[];for(let m=0;m<256;m++){let L=Array.from({length:8},(_,i)=>i+1).filter(i=>m>>(i-1)&1);if(L.length===3)triples.push(L)}
 function multisets(n,op){let out=new Map(),C=Array(8).fill(0);function rec(i,k){if(k===n){let key=C.join(",");out.set(key,(out.get(key)||0)+1);return}for(let j=i;j<triples.length;j++){const T=triples[j];if(op&&!T.some(x=>T.includes(neg(x))))continue;for(const x of T)C[x-1]++;rec(j,k+1);for(const x of T)C[x-1]--}}rec(0,0);return out}
 const rows=[];
 for(const cap of [[3,2,2,1],[3,2,1,2],[3,1,2,2],[2,2,2,2]]){
 const profiles=[1,3,4,5].map(l=>{const supports=new Map();for(let i=0;i<4;i++)for(let j=0;j<4;j++)for(let k=0;k<4;k++){
 let T=[i,j,k],U=[...new Set(T)];if(U.length>2||U.length===2&&!par(dif(square[U[0]],square[U[1]]),l))continue;let C=cap.map((_,h)=>T.filter(x=>x===h).length);if(C.some((x,h)=>x>cap[h]))continue;supports.set(C.join(","),C)}
 const vals=[...supports.values()];let combos=[];for(const a of vals)for(const b of vals)combos.push({l,a,b,good:a.every((x,i)=>x+b[i]<=3)});return combos});
 const total=[0,0,0,0],C=cap.map(()=>Array(8).fill(0));let all=0,capacity=0,op=0,ways=0;const maps=cap.map(n=>multisets(n,cap.includes(3)&&n!==3));
 for(const a of profiles[0])for(const b of profiles[1])for(const c of profiles[2])for(const d of profiles[3]){
 let P=[a,b,c,d];if(!cap.every((x,i)=>P.reduce((s,p)=>s+p.a[i]+p.b[i],0)===3*x))continue;all++;if(!P.every(p=>p.good))continue;capacity++;
 for(const p of P)for(let i=0;i<4;i++){C[i][p.l-1]=p.a[i];C[i][neg(p.l)-1]=p.b[i]}
 const n=C.map((r,i)=>maps[i].get(r.join(","))||0);if(n.every(Boolean)){op++;ways+=n.reduce((a,b)=>a*b,1)}}
 rows.push({cap,all,capacity,op,ways})}
 return {caps,rows}
}
console.log(JSON.stringify(replay(),null,2));
