function field7(){
 const p=7,n=49,mod=x=>(x%7+7)%7,pack=(x,y)=>mod(x)+7*mod(y),x=u=>u%7,y=u=>Math.floor(u/7),add=(u,v)=>pack(x(u)+x(v),y(u)+y(v)),neg=u=>pack(-x(u),-y(u)),sub=(u,v)=>add(u,neg(v)),mul=(u,v)=>pack(x(u)*x(v)-y(u)*y(v),x(u)*y(v)+y(u)*x(v)),norm=u=>mod(x(u)**2+y(u)**2),conj=u=>pack(x(u),-y(u)),dot=(u,v)=>mod(x(u)*x(v)+y(u)*y(v)),inv=u=>{for(let j=1;j<49;j++)if(mul(u,j)===1)return j;throw Error()};
 return {mod,n,pack,x,y,add,neg,sub,mul,norm,conj,dot,inv};
}

function stepTest(C){
 const F=field7(),{add,sub,mul,norm}=F,D=[1,7,16,19],H=Array.from({length:49},(_,i)=>i).filter(x=>norm(x)===1),yes=Array(49).fill(false);for(let i of C)yes[i]=true;
 for(const u of D){const f=Array.from({length:49},(_,i)=>i),exists=Array.from({length:49},(_,i)=>yes[i]&&yes[add(i,u)]),find=v=>{while(f[v]!==v){f[v]=f[f[v]];v=f[v]}return v};
 for(let i=0;i<49;i++)if(exists[i])for(let v of H){if(v===u||add(v,u)===0)continue;const j=add(i,v);if(exists[j])f[find(i)]=find(j)}
 const visited=Array(49).fill(false);for(let i=0;i<49;i++)if(!visited[i]){let row=[],j=i;do{visited[j]=true;row.push(j);j=add(j,u)}while(j!==i);
 if(row.every(q=>exists[q])){let count=new Set(row.map(find)).size;if(count<=2)return {u,row,count}}}
 }
 return null
}
function holeOrbits(max){
 const F=field7(),all=Array.from({length:49},(_,i)=>i),units=all.filter(a=>F.norm(a)===1),maps=[];
 for(let u of units)for(let b of [false,true])maps.push(all.map(x=>F.mul(u,b?F.conj(x):x)));
 const canonical=A=>{if(!A.length)return '';let best=null;for(let t of A)for(const z of maps){let key=A.map(x=>z[F.sub(x,t)]).sort((a,b)=>a-b).map(x=>String.fromCharCode(65+x)).join('');if(best===null||key<best)best=key}return best};
 const levels=[[[]]];for(let k=0;k<max;k++){let q=new Set(),r=[];for(let A of levels[k])for(let v of all)if(!A.includes(v)){let B=A.concat(v),id=canonical(B);if(!q.has(id)){q.add(id);r.push(Array.from(id,c=>c.charCodeAt(0)-65))}}levels.push(r)}
 const res=[];for(const X of levels){let n=0,ex=null;for(let A of X)if(!stepTest(all.filter(x=>!A.includes(x)))){n++;if(ex===null)ex=A}res.push({holes:X[0].length,orbits:X.length,escaped:n,example:ex})}
 return res;
}
const result=holeOrbits(6);
if(result.some(r=>r.escaped))throw Error('unresolved');
console.log(JSON.stringify(result,null,2));
