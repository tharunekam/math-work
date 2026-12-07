export function determinant(M){if(M.length===1)return M[0][0];return M[0].reduce((s,x,j)=>s+(j%2?-1:1)*x*determinant(M.slice(1).map(r=>r.filter((_,i)=>i!==j))),0);}
export function supports(T){
 const n=T[0].v.length,set=new Map();for(const x of T)for(const y of T){let w=x.v.map((z,i)=>z-y.v[i]);if(!w.some(Boolean))continue;if(w.find(Boolean)<0)w=w.map(a=>-a);set.set(w.join(','),w);}
 let rows=[...set.values()],values=new Set();function scan(i,cur){if(cur.length===n){const d=Math.abs(determinant(cur));if(d)values.add(d);return;}for(let j=i;j<=rows.length-(n-cur.length);j++)scan(j+1,[...cur,rows[j]]);}
 scan(0,[]);return {rows:rows.length,values:[...values].sort((a,b)=>a-b)};
}